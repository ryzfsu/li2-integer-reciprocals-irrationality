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
def q11EdgeS002G006082P01U : Rat := ((1268175919515066641047 : Rat) / 627759102218075702500)
def q11EdgeS002G006082P01LogArgument : Rat := ((1617313292801516527652494589105439145256209 : Rat) / 394081490417644418386395322020868506250000)
def q11EdgeS002G006082P01AtanArgument : Rat := ((1268175919515066641047 : Rat) / 95095372987500000000)
theorem q11EdgeS002G006082P01U_exact : q11EdgeS002G006082X - pinnedEdge 1 = q11EdgeS002G006082P01U := by
  have hBridge1 : q11EdgeS002G006082X = N3.frac (3007171165693690058969) (1255518204436151405000) := rfl
  have hBridge2 : pinnedEdge 1 = N3.frac (12) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1255518204436151405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (627759102218075702500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3007171165693690058969 : Int) * 32 - (12 : Int) * 1255518204436151405000) * (627759102218075702500 : Int) = (1268175919515066641047 : Int) * 1255518204436151405000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G006082X - pinnedEdge 1) = N3.frac (1268175919515066641047) (627759102218075702500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G006082P01U = N3.frac (1268175919515066641047) (627759102218075702500) := rfl
  have hInt9 : (627759102218075702500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (627759102218075702500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1268175919515066641047 : Int) * 627759102218075702500 = (1268175919515066641047 : Int) * 627759102218075702500 := rfl
  have hBridge12 : (q11EdgeS002G006082X - pinnedEdge 1) = q11EdgeS002G006082P01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G006082P01LogArgument_exact : q11EdgeS002G006082P01U ^ 2 + q11EdgeS002G006082Y ^ 2 = q11EdgeS002G006082P01LogArgument := by
  have hBridge1 : q11EdgeS002G006082P01U = N3.frac (1268175919515066641047) (627759102218075702500) := rfl
  have hInt2 : (627759102218075702500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (627759102218075702500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (394081490417644418386395322020868506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1268175919515066641047 : Int) * (1268175919515066641047 : Int) * (394081490417644418386395322020868506250000 : Int) = (1608270162837884782977338339105439145256209 : Int) * 627759102218075702500 * 627759102218075702500 := rfl
  have hBridge6 : (q11EdgeS002G006082P01U * q11EdgeS002G006082P01U) = N3.frac (1608270162837884782977338339105439145256209) (394081490417644418386395322020868506250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G006082P01U ^ 2) = (q11EdgeS002G006082P01U * q11EdgeS002G006082P01U) := pow_two q11EdgeS002G006082P01U
  have hBridge8 : (q11EdgeS002G006082P01U ^ 2) = N3.frac (1608270162837884782977338339105439145256209) (394081490417644418386395322020868506250000) := hBridge7.trans hBridge6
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
  have hInt20 : ((1608270162837884782977338339105439145256209 : Int) * 63053038466823106941823251523338961 + (1446900794181079148025000000000000 : Int) * 394081490417644418386395322020868506250000) * (394081490417644418386395322020868506250000 : Int) = (1617313292801516527652494589105439145256209 : Int) * 394081490417644418386395322020868506250000 * 63053038466823106941823251523338961 := rfl
  have hBridge21 : ((q11EdgeS002G006082P01U ^ 2) + (q11EdgeS002G006082Y ^ 2)) = N3.frac (1617313292801516527652494589105439145256209) (394081490417644418386395322020868506250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G006082P01LogArgument = N3.frac (1617313292801516527652494589105439145256209) (394081490417644418386395322020868506250000) := rfl
  have hInt23 : (394081490417644418386395322020868506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (394081490417644418386395322020868506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1617313292801516527652494589105439145256209 : Int) * 394081490417644418386395322020868506250000 = (1617313292801516527652494589105439145256209 : Int) * 394081490417644418386395322020868506250000 := rfl
  have hBridge26 : ((q11EdgeS002G006082P01U ^ 2) + (q11EdgeS002G006082Y ^ 2)) = q11EdgeS002G006082P01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G006082P01AtanArgument_exact : q11EdgeS002G006082P01U / q11EdgeS002G006082Y = q11EdgeS002G006082P01AtanArgument := by
  have hBridge1 : q11EdgeS002G006082P01U = N3.frac (1268175919515066641047) (627759102218075702500) := rfl
  have hBridge2 : q11EdgeS002G006082Y = N3.frac (38038149195000000) (251103640887230281) := rfl
  have hInt3 : (627759102218075702500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (251103640887230281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (95095372987500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (38038149195000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1268175919515066641047 : Int) * 251103640887230281 * (95095372987500000000 : Int) = (1268175919515066641047 : Int) * 627759102218075702500 * (38038149195000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G006082P01U / q11EdgeS002G006082Y) = N3.frac (1268175919515066641047) (95095372987500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G006082P01AtanArgument = N3.frac (1268175919515066641047) (95095372987500000000) := rfl
  have hInt10 : (95095372987500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (95095372987500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1268175919515066641047 : Int) * 95095372987500000000 = (1268175919515066641047 : Int) * 95095372987500000000 := rfl
  have hBridge13 : (q11EdgeS002G006082P01U / q11EdgeS002G006082Y) = q11EdgeS002G006082P01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G006082P01LogK : Int := 2
def q11EdgeS002G006082P01LogDown : Rat := ((1128100922291 : Rat) / 1099511627776)
def q11EdgeS002G006082P01LogUp : Rat := ((282025230573 : Rat) / 274877906944)
def q11EdgeS002G006082P01LogY : Rat := ((28589294515 : Rat) / 2227612550067)
theorem q11EdgeS002G006082P01LogK_exact : logRed q11EdgeS002G006082P01LogArgument = q11EdgeS002G006082P01LogK := by
  have hBridge1 : q11EdgeS002G006082P01LogArgument = N3.frac (1617313292801516527652494589105439145256209) (394081490417644418386395322020868506250000) := rfl
  have hInt2 : (394081490417644418386395322020868506250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-132316072003882335207843803198848703041311 : Int) * 1617313292801516527652494589105439145256209 + (543026118472018737807113243229732612446737 : Int) * 394081490417644418386395322020868506250000 = 1 := rfl
  have hBridge4 : q11EdgeS002G006082P01LogArgument.num = (1617313292801516527652494589105439145256209 : Int) ∧ q11EdgeS002G006082P01LogArgument.den = (394081490417644418386395322020868506250000 : Nat) := N3.canonical hInt2 (-132316072003882335207843803198848703041311) (543026118472018737807113243229732612446737) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 140 ≤ 1617313292801516527652494589105439145256209 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (1617313292801516527652494589105439145256209 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 1617313292801516527652494589105439145256209 = 140 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 138 ≤ 394081490417644418386395322020868506250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (394081490417644418386395322020868506250000 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 394081490417644418386395322020868506250000 = 138 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (394081490417644418386395322020868506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1576325961670577673545581288083474025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1617313292801516527652494589105439145256209 : Int) * 1 * (1576325961670577673545581288083474025000000 : Int) = (1617313292801516527652494589105439145256209 : Int) * 394081490417644418386395322020868506250000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS002G006082P01LogArgument / pow2z (2 : Int)) = N3.frac (1617313292801516527652494589105439145256209) (1576325961670577673545581288083474025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (1576325961670577673545581288083474025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1576325961670577673545581288083474024999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (1617313292801516527652494589105439145256209 : Int) * 3 ≤ (4 : Int) * 1576325961670577673545581288083474025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1453363968277761111224841385017578664231373 rfl
  have hBridge42 : (q11EdgeS002G006082P01LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (1576325961670577673545581288083474025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1576325961670577673545581288083474024999999 rfl
  have hInt45 : (2 : Int) * 1576325961670577673545581288083474025000000 ≤ (1617313292801516527652494589105439145256209 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1699287955063394235866321191149369385768627 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G006082P01LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (140 : Int) - 138 = 2 := rfl
  have he : (Nat.log2 q11EdgeS002G006082P01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G006082P01LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1617313292801516527652494589105439145256209 : Int) - (Nat.log2 394081490417644418386395322020868506250000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G006082P01LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS002G006082P01LogDown_exact : rdn (q11EdgeS002G006082P01LogArgument / pow2z q11EdgeS002G006082P01LogK) = q11EdgeS002G006082P01LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G006082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G006082P01LogK]
  have hBridge8 : pow2z q11EdgeS002G006082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G006082P01LogArgument = N3.frac (1617313292801516527652494589105439145256209) (394081490417644418386395322020868506250000) := rfl
  have hInt10 : (394081490417644418386395322020868506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1576325961670577673545581288083474025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1617313292801516527652494589105439145256209 : Int) * 1 * (1576325961670577673545581288083474025000000 : Int) = (1617313292801516527652494589105439145256209 : Int) * 394081490417644418386395322020868506250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G006082P01LogArgument / pow2z q11EdgeS002G006082P01LogK) = N3.frac (1617313292801516527652494589105439145256209) (1576325961670577673545581288083474025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1576325961670577673545581288083474025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1128100922291 : Int) * 1576325961670577673545581288083474025000000 ≤ (1617313292801516527652494589105439145256209 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 131751955038278619674854898122474885861184 rfl
  have hInt18 : (1617313292801516527652494589105439145256209 : Int) * 1099511627776 < ((1128100922291 : Int)+1) * 1576325961670577673545581288083474025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1444574006632299053870726389960999139138815 rfl
  have hBridge19 : (rdn (q11EdgeS002G006082P01LogArgument / pow2z q11EdgeS002G006082P01LogK)) = N3.frac (1128100922291) 1099511627776 := root129_rdn_cert (1128100922291 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G006082P01LogDown = N3.frac (1128100922291) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1128100922291 : Int) * 1099511627776 = (1128100922291 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G006082P01LogArgument / pow2z q11EdgeS002G006082P01LogK)) = q11EdgeS002G006082P01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G006082P01LogUp_exact : rup (q11EdgeS002G006082P01LogArgument / pow2z q11EdgeS002G006082P01LogK) = q11EdgeS002G006082P01LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G006082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G006082P01LogK]
  have hBridge8 : pow2z q11EdgeS002G006082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G006082P01LogArgument = N3.frac (1617313292801516527652494589105439145256209) (394081490417644418386395322020868506250000) := rfl
  have hInt10 : (394081490417644418386395322020868506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1576325961670577673545581288083474025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1617313292801516527652494589105439145256209 : Int) * 1 * (1576325961670577673545581288083474025000000 : Int) = (1617313292801516527652494589105439145256209 : Int) * 394081490417644418386395322020868506250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G006082P01LogArgument / pow2z q11EdgeS002G006082P01LogK) = N3.frac (1617313292801516527652494589105439145256209) (1576325961670577673545581288083474025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1576325961670577673545581288083474025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1128100922292 : Int)-1) * 1576325961670577673545581288083474025000000 < (1617313292801516527652494589105439145256209 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 131751955038278619674854898122474885861183 rfl
  have hInt18 : (1617313292801516527652494589105439145256209 : Int) * 1099511627776 ≤ (1128100922292 : Int) * 1576325961670577673545581288083474025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1444574006632299053870726389960999139138816 rfl
  have hBridge19 : (rup (q11EdgeS002G006082P01LogArgument / pow2z q11EdgeS002G006082P01LogK)) = N3.frac (1128100922292) 1099511627776 := root129_rup_cert (1128100922292 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G006082P01LogUp = N3.frac (282025230573) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1128100922292 : Int) * 274877906944 = (282025230573 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G006082P01LogArgument / pow2z q11EdgeS002G006082P01LogK)) = q11EdgeS002G006082P01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G006082P01LogY_exact : logCoordinate q11EdgeS002G006082P01LogDown = q11EdgeS002G006082P01LogY := by
  have hBridge1 : q11EdgeS002G006082P01LogDown = N3.frac (1128100922291) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1128100922291 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (28589294515 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G006082P01LogDown - (1 : Rat)) = N3.frac (28589294515) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1128100922291 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2227612550067 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G006082P01LogDown + (1 : Rat)) = N3.frac (2227612550067) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2227612550067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2227612550067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (28589294515 : Int) * 1099511627776 * (2227612550067 : Int) = (28589294515 : Int) * 1099511627776 * (2227612550067 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G006082P01LogDown - (1 : Rat)) / (q11EdgeS002G006082P01LogDown + (1 : Rat))) = N3.frac (28589294515) (2227612550067) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G006082P01LogDown = ((q11EdgeS002G006082P01LogDown - (1 : Rat)) / (q11EdgeS002G006082P01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G006082P01LogDown = N3.frac (28589294515) (2227612550067) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G006082P01LogY = N3.frac (28589294515) (2227612550067) := rfl
  have hInt23 : (2227612550067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2227612550067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (28589294515 : Int) * 2227612550067 = (28589294515 : Int) * 2227612550067 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G006082P01LogDown = q11EdgeS002G006082P01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G006082P01LogH0 : Rat := ((231692049532235777105074957274837768684654450581574688787910354257897293267353813410203455803950552492443473794157987538164348 : Rat) / 231679328085064185522272754772831435530638436387587915661633414707571750137155882088114905096347598759225634304078977320131573)
def q11EdgeS002G006082P01LogH1 : Rat := ((15564301733844715836194455408224327201882494963222157008024091741289751597704605927731033822453868079 : Rat) / 46688290560879826811394481050317992848833199335725613638956943557921170119349110256818195669020261357)
def q11EdgeS002G006082P01LogH2 : Rat := ((9409786293483996864527482753412612181510699451989414869859117965364784961888 : Rat) / 47043396005896536011573639063086308935557653922916235788432818804570460635065)
def q11EdgeS002G006082P01LogH3 : Rat := ((270898718439620156832058412626684356495586386453031 : Rat) / 1896048093585114381678032731532622280347276251836317)
def q11EdgeS002G006082P01LogH4 : Rat := ((6065798948358201897835156 : Rat) / 54584834405376028398749379)
def q11EdgeS002G006082P01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G006082P01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G006082P01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G006082P01LogP1 : Rat := ((817347760865409085225 : Rat) / 4962257673216002581704489)
def q11EdgeS002G006082P01LogP2 : Rat := ((668057362191697955333538576789971313300625 : Rat) / 24624001215391095865948477032891198446068522751121)
def q11EdgeS002G006082P01LogP3 : Rat := ((546035189117035925080591637227571572892581541547485756670765625 : Rat) / 122190638976354638991100361202821581650799101098483729320604724167715482169)
def q11EdgeS002G006082P01LogP4 : Rat := ((446300639178529504718583329550144678518326013646367815906085320657914221031625390625 : Rat) / 606341435855582166381746507146986920114716874489943034272168098154820391160378055283353190506756641)
def q11EdgeS002G006082P01LogP5 : Rat := ((364782828105371958662467528920334080946799303206534390334955245415794416693710243365966135095664541015625 : Rat) / 3008822442663171240548996815231577084813486186851791112488745645552879871911115351793700066186332451418514731221804900261449)
def q11EdgeS002G006082P01LogP6 : Rat := ((298154427754077187956038797490222818257737638538982388182875655523126535381708694421793531478851676182017037053801523681640625 : Rat) / 14930552253449837458432839994248346674140616584970659590611487420849578333576206483832035573152687991686335061626933486729184172766815671180156944561)
theorem q11EdgeS002G006082P01LogH6_exact : hsum (q11EdgeS002G006082P01LogY ^ 2) 6 0 = q11EdgeS002G006082P01LogH6 := by
  have hBridge1 : q11EdgeS002G006082P01LogY = N3.frac (28589294515) (2227612550067) := rfl
  have hInt2 : (2227612550067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2227612550067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4962257673216002581704489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (28589294515 : Int) * (28589294515 : Int) * (4962257673216002581704489 : Int) = (817347760865409085225 : Int) * 2227612550067 * 2227612550067 := rfl
  have hBridge6 : (q11EdgeS002G006082P01LogY * q11EdgeS002G006082P01LogY) = N3.frac (817347760865409085225) (4962257673216002581704489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G006082P01LogY ^ 2) = (q11EdgeS002G006082P01LogY * q11EdgeS002G006082P01LogY) := pow_two q11EdgeS002G006082P01LogY
  have hBridge8 : (q11EdgeS002G006082P01LogY ^ 2) = N3.frac (817347760865409085225) (4962257673216002581704489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G006082P01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G006082P01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G006082P01LogH5_exact : hsum (q11EdgeS002G006082P01LogY ^ 2) 5 1 = q11EdgeS002G006082P01LogH5 := by
  have hBridge1 : q11EdgeS002G006082P01LogY = N3.frac (28589294515) (2227612550067) := rfl
  have hInt2 : (2227612550067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2227612550067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4962257673216002581704489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (28589294515 : Int) * (28589294515 : Int) * (4962257673216002581704489 : Int) = (817347760865409085225 : Int) * 2227612550067 * 2227612550067 := rfl
  have hBridge6 : (q11EdgeS002G006082P01LogY * q11EdgeS002G006082P01LogY) = N3.frac (817347760865409085225) (4962257673216002581704489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G006082P01LogY ^ 2) = (q11EdgeS002G006082P01LogY * q11EdgeS002G006082P01LogY) := pow_two q11EdgeS002G006082P01LogY
  have hBridge8 : (q11EdgeS002G006082P01LogY ^ 2) = N3.frac (817347760865409085225) (4962257673216002581704489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G006082P01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G006082P01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4962257673216002581704489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (817347760865409085225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4962257673216002581704489 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G006082P01LogY ^ 2) * q11EdgeS002G006082P01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G006082P01LogY ^ 2) * q11EdgeS002G006082P01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G006082P01LogY ^ 2) * q11EdgeS002G006082P01LogH6)) = q11EdgeS002G006082P01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G006082P01LogY ^ 2) 5 0 q11EdgeS002G006082P01LogH6 q11EdgeS002G006082P01LogH5 q11EdgeS002G006082P01LogH6_exact hBridge32
theorem q11EdgeS002G006082P01LogH4_exact : hsum (q11EdgeS002G006082P01LogY ^ 2) 4 2 = q11EdgeS002G006082P01LogH4 := by
  have hBridge1 : q11EdgeS002G006082P01LogY = N3.frac (28589294515) (2227612550067) := rfl
  have hInt2 : (2227612550067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2227612550067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4962257673216002581704489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (28589294515 : Int) * (28589294515 : Int) * (4962257673216002581704489 : Int) = (817347760865409085225 : Int) * 2227612550067 * 2227612550067 := rfl
  have hBridge6 : (q11EdgeS002G006082P01LogY * q11EdgeS002G006082P01LogY) = N3.frac (817347760865409085225) (4962257673216002581704489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G006082P01LogY ^ 2) = (q11EdgeS002G006082P01LogY * q11EdgeS002G006082P01LogY) := pow_two q11EdgeS002G006082P01LogY
  have hBridge8 : (q11EdgeS002G006082P01LogY ^ 2) = N3.frac (817347760865409085225) (4962257673216002581704489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G006082P01LogH4 = N3.frac (6065798948358201897835156) (54584834405376028398749379) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G006082P01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4962257673216002581704489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (54584834405376028398749379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (817347760865409085225 : Int) * (1 : Int) * (54584834405376028398749379 : Int) = (817347760865409085225 : Int) * 4962257673216002581704489 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G006082P01LogY ^ 2) * q11EdgeS002G006082P01LogH5) = N3.frac (817347760865409085225) (54584834405376028398749379) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (54584834405376028398749379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (54584834405376028398749379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 54584834405376028398749379 + (817347760865409085225 : Int) * 9) * (54584834405376028398749379 : Int) = (6065798948358201897835156 : Int) * 9 * 54584834405376028398749379 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G006082P01LogY ^ 2) * q11EdgeS002G006082P01LogH5)) = N3.frac (6065798948358201897835156) (54584834405376028398749379) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (54584834405376028398749379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (54584834405376028398749379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6065798948358201897835156 : Int) * 54584834405376028398749379 = (6065798948358201897835156 : Int) * 54584834405376028398749379 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G006082P01LogY ^ 2) * q11EdgeS002G006082P01LogH5)) = q11EdgeS002G006082P01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G006082P01LogY ^ 2) 4 1 q11EdgeS002G006082P01LogH5 q11EdgeS002G006082P01LogH4 q11EdgeS002G006082P01LogH5_exact hBridge32
theorem q11EdgeS002G006082P01LogH3_exact : hsum (q11EdgeS002G006082P01LogY ^ 2) 3 3 = q11EdgeS002G006082P01LogH3 := by
  have hBridge1 : q11EdgeS002G006082P01LogY = N3.frac (28589294515) (2227612550067) := rfl
  have hInt2 : (2227612550067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2227612550067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4962257673216002581704489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (28589294515 : Int) * (28589294515 : Int) * (4962257673216002581704489 : Int) = (817347760865409085225 : Int) * 2227612550067 * 2227612550067 := rfl
  have hBridge6 : (q11EdgeS002G006082P01LogY * q11EdgeS002G006082P01LogY) = N3.frac (817347760865409085225) (4962257673216002581704489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G006082P01LogY ^ 2) = (q11EdgeS002G006082P01LogY * q11EdgeS002G006082P01LogY) := pow_two q11EdgeS002G006082P01LogY
  have hBridge8 : (q11EdgeS002G006082P01LogY ^ 2) = N3.frac (817347760865409085225) (4962257673216002581704489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G006082P01LogH3 = N3.frac (270898718439620156832058412626684356495586386453031) (1896048093585114381678032731532622280347276251836317) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G006082P01LogH4 = N3.frac (6065798948358201897835156) (54584834405376028398749379) := rfl
  have hInt19 : (4962257673216002581704489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (54584834405376028398749379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (270864013369302054525433247361803182906753750262331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (817347760865409085225 : Int) * (6065798948358201897835156 : Int) * (270864013369302054525433247361803182906753750262331 : Int) = (4957867188300329517880752125881941261805170100 : Int) * 4962257673216002581704489 * 54584834405376028398749379 := rfl
  have hBridge23 : ((q11EdgeS002G006082P01LogY ^ 2) * q11EdgeS002G006082P01LogH4) = N3.frac (4957867188300329517880752125881941261805170100) (270864013369302054525433247361803182906753750262331) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (270864013369302054525433247361803182906753750262331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1896048093585114381678032731532622280347276251836317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 270864013369302054525433247361803182906753750262331 + (4957867188300329517880752125881941261805170100 : Int) * 7) * (1896048093585114381678032731532622280347276251836317 : Int) = (270898718439620156832058412626684356495586386453031 : Int) * 7 * 270864013369302054525433247361803182906753750262331 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G006082P01LogY ^ 2) * q11EdgeS002G006082P01LogH4)) = N3.frac (270898718439620156832058412626684356495586386453031) (1896048093585114381678032731532622280347276251836317) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1896048093585114381678032731532622280347276251836317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1896048093585114381678032731532622280347276251836317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (270898718439620156832058412626684356495586386453031 : Int) * 1896048093585114381678032731532622280347276251836317 = (270898718439620156832058412626684356495586386453031 : Int) * 1896048093585114381678032731532622280347276251836317 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G006082P01LogY ^ 2) * q11EdgeS002G006082P01LogH4)) = q11EdgeS002G006082P01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G006082P01LogY ^ 2) 3 2 q11EdgeS002G006082P01LogH4 q11EdgeS002G006082P01LogH3 q11EdgeS002G006082P01LogH4_exact hBridge32
theorem q11EdgeS002G006082P01LogH2_exact : hsum (q11EdgeS002G006082P01LogY ^ 2) 2 4 = q11EdgeS002G006082P01LogH2 := by
  have hBridge1 : q11EdgeS002G006082P01LogY = N3.frac (28589294515) (2227612550067) := rfl
  have hInt2 : (2227612550067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2227612550067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4962257673216002581704489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (28589294515 : Int) * (28589294515 : Int) * (4962257673216002581704489 : Int) = (817347760865409085225 : Int) * 2227612550067 * 2227612550067 := rfl
  have hBridge6 : (q11EdgeS002G006082P01LogY * q11EdgeS002G006082P01LogY) = N3.frac (817347760865409085225) (4962257673216002581704489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G006082P01LogY ^ 2) = (q11EdgeS002G006082P01LogY * q11EdgeS002G006082P01LogY) := pow_two q11EdgeS002G006082P01LogY
  have hBridge8 : (q11EdgeS002G006082P01LogY ^ 2) = N3.frac (817347760865409085225) (4962257673216002581704489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G006082P01LogH2 = N3.frac (9409786293483996864527482753412612181510699451989414869859117965364784961888) (47043396005896536011573639063086308935557653922916235788432818804570460635065) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G006082P01LogH3 = N3.frac (270898718439620156832058412626684356495586386453031) (1896048093585114381678032731532622280347276251836317) := rfl
  have hInt19 : (4962257673216002581704489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1896048093585114381678032731532622280347276251836317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9408679201179307202314727812617261787111530784583247157686563760914092127013 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (817347760865409085225 : Int) * (270898718439620156832058412626684356495586386453031 : Int) * (9408679201179307202314727812617261787111530784583247157686563760914092127013 : Int) = (221418460937932442550988159070078879833733481233542434510840890138566975 : Int) * 4962257673216002581704489 * 1896048093585114381678032731532622280347276251836317 := rfl
  have hBridge23 : ((q11EdgeS002G006082P01LogY ^ 2) * q11EdgeS002G006082P01LogH3) = N3.frac (221418460937932442550988159070078879833733481233542434510840890138566975) (9408679201179307202314727812617261787111530784583247157686563760914092127013) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9408679201179307202314727812617261787111530784583247157686563760914092127013 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (47043396005896536011573639063086308935557653922916235788432818804570460635065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9408679201179307202314727812617261787111530784583247157686563760914092127013 + (221418460937932442550988159070078879833733481233542434510840890138566975 : Int) * 5) * (47043396005896536011573639063086308935557653922916235788432818804570460635065 : Int) = (9409786293483996864527482753412612181510699451989414869859117965364784961888 : Int) * 5 * 9408679201179307202314727812617261787111530784583247157686563760914092127013 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G006082P01LogY ^ 2) * q11EdgeS002G006082P01LogH3)) = N3.frac (9409786293483996864527482753412612181510699451989414869859117965364784961888) (47043396005896536011573639063086308935557653922916235788432818804570460635065) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (47043396005896536011573639063086308935557653922916235788432818804570460635065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (47043396005896536011573639063086308935557653922916235788432818804570460635065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (9409786293483996864527482753412612181510699451989414869859117965364784961888 : Int) * 47043396005896536011573639063086308935557653922916235788432818804570460635065 = (9409786293483996864527482753412612181510699451989414869859117965364784961888 : Int) * 47043396005896536011573639063086308935557653922916235788432818804570460635065 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G006082P01LogY ^ 2) * q11EdgeS002G006082P01LogH3)) = q11EdgeS002G006082P01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G006082P01LogY ^ 2) 2 3 q11EdgeS002G006082P01LogH3 q11EdgeS002G006082P01LogH2 q11EdgeS002G006082P01LogH3_exact hBridge32
theorem q11EdgeS002G006082P01LogH1_exact : hsum (q11EdgeS002G006082P01LogY ^ 2) 1 5 = q11EdgeS002G006082P01LogH1 := by
  have hBridge1 : q11EdgeS002G006082P01LogY = N3.frac (28589294515) (2227612550067) := rfl
  have hInt2 : (2227612550067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2227612550067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4962257673216002581704489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (28589294515 : Int) * (28589294515 : Int) * (4962257673216002581704489 : Int) = (817347760865409085225 : Int) * 2227612550067 * 2227612550067 := rfl
  have hBridge6 : (q11EdgeS002G006082P01LogY * q11EdgeS002G006082P01LogY) = N3.frac (817347760865409085225) (4962257673216002581704489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G006082P01LogY ^ 2) = (q11EdgeS002G006082P01LogY * q11EdgeS002G006082P01LogY) := pow_two q11EdgeS002G006082P01LogY
  have hBridge8 : (q11EdgeS002G006082P01LogY ^ 2) = N3.frac (817347760865409085225) (4962257673216002581704489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G006082P01LogH1 = N3.frac (15564301733844715836194455408224327201882494963222157008024091741289751597704605927731033822453868079) (46688290560879826811394481050317992848833199335725613638956943557921170119349110256818195669020261357) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G006082P01LogH2 = N3.frac (9409786293483996864527482753412612181510699451989414869859117965364784961888) (47043396005896536011573639063086308935557653922916235788432818804570460635065) := rfl
  have hInt19 : (4962257673216002581704489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (47043396005896536011573639063086308935557653922916235788432818804570460635065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (46688290560879826811394481050317992848833199335725613638956943557921170119349110256818195669020261357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (817347760865409085225 : Int) * (9409786293483996864527482753412612181510699451989414869859117965364784961888 : Int) * (46688290560879826811394481050317992848833199335725613638956943557921170119349110256818195669020261357 : Int) = (1538213551440232396295058118329585604761851313619128371777221982694891254902508791635266113780960 : Int) * 4962257673216002581704489 * 47043396005896536011573639063086308935557653922916235788432818804570460635065 := rfl
  have hBridge23 : ((q11EdgeS002G006082P01LogY ^ 2) * q11EdgeS002G006082P01LogH2) = N3.frac (1538213551440232396295058118329585604761851313619128371777221982694891254902508791635266113780960) (46688290560879826811394481050317992848833199335725613638956943557921170119349110256818195669020261357) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (46688290560879826811394481050317992848833199335725613638956943557921170119349110256818195669020261357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (46688290560879826811394481050317992848833199335725613638956943557921170119349110256818195669020261357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 46688290560879826811394481050317992848833199335725613638956943557921170119349110256818195669020261357 + (1538213551440232396295058118329585604761851313619128371777221982694891254902508791635266113780960 : Int) * 3) * (46688290560879826811394481050317992848833199335725613638956943557921170119349110256818195669020261357 : Int) = (15564301733844715836194455408224327201882494963222157008024091741289751597704605927731033822453868079 : Int) * 3 * 46688290560879826811394481050317992848833199335725613638956943557921170119349110256818195669020261357 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G006082P01LogY ^ 2) * q11EdgeS002G006082P01LogH2)) = N3.frac (15564301733844715836194455408224327201882494963222157008024091741289751597704605927731033822453868079) (46688290560879826811394481050317992848833199335725613638956943557921170119349110256818195669020261357) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (46688290560879826811394481050317992848833199335725613638956943557921170119349110256818195669020261357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (46688290560879826811394481050317992848833199335725613638956943557921170119349110256818195669020261357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (15564301733844715836194455408224327201882494963222157008024091741289751597704605927731033822453868079 : Int) * 46688290560879826811394481050317992848833199335725613638956943557921170119349110256818195669020261357 = (15564301733844715836194455408224327201882494963222157008024091741289751597704605927731033822453868079 : Int) * 46688290560879826811394481050317992848833199335725613638956943557921170119349110256818195669020261357 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G006082P01LogY ^ 2) * q11EdgeS002G006082P01LogH2)) = q11EdgeS002G006082P01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G006082P01LogY ^ 2) 1 4 q11EdgeS002G006082P01LogH2 q11EdgeS002G006082P01LogH1 q11EdgeS002G006082P01LogH2_exact hBridge32
theorem q11EdgeS002G006082P01LogH0_exact : hsum (q11EdgeS002G006082P01LogY ^ 2) 0 6 = q11EdgeS002G006082P01LogH0 := by
  have hBridge1 : q11EdgeS002G006082P01LogY = N3.frac (28589294515) (2227612550067) := rfl
  have hInt2 : (2227612550067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2227612550067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4962257673216002581704489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (28589294515 : Int) * (28589294515 : Int) * (4962257673216002581704489 : Int) = (817347760865409085225 : Int) * 2227612550067 * 2227612550067 := rfl
  have hBridge6 : (q11EdgeS002G006082P01LogY * q11EdgeS002G006082P01LogY) = N3.frac (817347760865409085225) (4962257673216002581704489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G006082P01LogY ^ 2) = (q11EdgeS002G006082P01LogY * q11EdgeS002G006082P01LogY) := pow_two q11EdgeS002G006082P01LogY
  have hBridge8 : (q11EdgeS002G006082P01LogY ^ 2) = N3.frac (817347760865409085225) (4962257673216002581704489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G006082P01LogH0 = N3.frac (231692049532235777105074957274837768684654450581574688787910354257897293267353813410203455803950552492443473794157987538164348) (231679328085064185522272754772831435530638436387587915661633414707571750137155882088114905096347598759225634304078977320131573) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G006082P01LogH1 = N3.frac (15564301733844715836194455408224327201882494963222157008024091741289751597704605927731033822453868079) (46688290560879826811394481050317992848833199335725613638956943557921170119349110256818195669020261357) := rfl
  have hInt19 : (4962257673216002581704489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (46688290560879826811394481050317992848833199335725613638956943557921170119349110256818195669020261357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (231679328085064185522272754772831435530638436387587915661633414707571750137155882088114905096347598759225634304078977320131573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (817347760865409085225 : Int) * (15564301733844715836194455408224327201882494963222157008024091741289751597704605927731033822453868079 : Int) * (231679328085064185522272754772831435530638436387587915661633414707571750137155882088114905096347598759225634304078977320131573 : Int) = (12721447171591582802202502006333154016014193986773126276939550325543130197931322088550707602953733217839490079010218032775 : Int) * 4962257673216002581704489 * 46688290560879826811394481050317992848833199335725613638956943557921170119349110256818195669020261357 := rfl
  have hBridge23 : ((q11EdgeS002G006082P01LogY ^ 2) * q11EdgeS002G006082P01LogH1) = N3.frac (12721447171591582802202502006333154016014193986773126276939550325543130197931322088550707602953733217839490079010218032775) (231679328085064185522272754772831435530638436387587915661633414707571750137155882088114905096347598759225634304078977320131573) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (231679328085064185522272754772831435530638436387587915661633414707571750137155882088114905096347598759225634304078977320131573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (231679328085064185522272754772831435530638436387587915661633414707571750137155882088114905096347598759225634304078977320131573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 231679328085064185522272754772831435530638436387587915661633414707571750137155882088114905096347598759225634304078977320131573 + (12721447171591582802202502006333154016014193986773126276939550325543130197931322088550707602953733217839490079010218032775 : Int) * 1) * (231679328085064185522272754772831435530638436387587915661633414707571750137155882088114905096347598759225634304078977320131573 : Int) = (231692049532235777105074957274837768684654450581574688787910354257897293267353813410203455803950552492443473794157987538164348 : Int) * 1 * 231679328085064185522272754772831435530638436387587915661633414707571750137155882088114905096347598759225634304078977320131573 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G006082P01LogY ^ 2) * q11EdgeS002G006082P01LogH1)) = N3.frac (231692049532235777105074957274837768684654450581574688787910354257897293267353813410203455803950552492443473794157987538164348) (231679328085064185522272754772831435530638436387587915661633414707571750137155882088114905096347598759225634304078977320131573) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (231679328085064185522272754772831435530638436387587915661633414707571750137155882088114905096347598759225634304078977320131573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (231679328085064185522272754772831435530638436387587915661633414707571750137155882088114905096347598759225634304078977320131573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (231692049532235777105074957274837768684654450581574688787910354257897293267353813410203455803950552492443473794157987538164348 : Int) * 231679328085064185522272754772831435530638436387587915661633414707571750137155882088114905096347598759225634304078977320131573 = (231692049532235777105074957274837768684654450581574688787910354257897293267353813410203455803950552492443473794157987538164348 : Int) * 231679328085064185522272754772831435530638436387587915661633414707571750137155882088114905096347598759225634304078977320131573 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G006082P01LogY ^ 2) * q11EdgeS002G006082P01LogH1)) = q11EdgeS002G006082P01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G006082P01LogY ^ 2) 0 5 q11EdgeS002G006082P01LogH1 q11EdgeS002G006082P01LogH0 q11EdgeS002G006082P01LogH1_exact hBridge32
theorem q11EdgeS002G006082P01LogP0_exact : (q11EdgeS002G006082P01LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G006082P01LogP0 := by
  have hBridge1 : q11EdgeS002G006082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G006082P01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G006082P01LogP1_exact : (q11EdgeS002G006082P01LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G006082P01LogP1 := by
  have hBridge1 : q11EdgeS002G006082P01LogP1 = N3.frac (817347760865409085225) (4962257673216002581704489) := rfl
  have hBridge2 : q11EdgeS002G006082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G006082P01LogY = N3.frac (28589294515) (2227612550067) := rfl
  have hInt4 : (2227612550067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2227612550067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4962257673216002581704489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (28589294515 : Int) * (28589294515 : Int) * (4962257673216002581704489 : Int) = (817347760865409085225 : Int) * 2227612550067 * 2227612550067 := rfl
  have hBridge8 : (q11EdgeS002G006082P01LogY * q11EdgeS002G006082P01LogY) = N3.frac (817347760865409085225) (4962257673216002581704489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G006082P01LogY ^ 2) = (q11EdgeS002G006082P01LogY * q11EdgeS002G006082P01LogY) := pow_two q11EdgeS002G006082P01LogY
  have hBridge10 : (q11EdgeS002G006082P01LogY ^ 2) = N3.frac (817347760865409085225) (4962257673216002581704489) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4962257673216002581704489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4962257673216002581704489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (817347760865409085225 : Int) * (4962257673216002581704489 : Int) = (817347760865409085225 : Int) * 1 * 4962257673216002581704489 := rfl
  have hBridge15 : (q11EdgeS002G006082P01LogP0 * (q11EdgeS002G006082P01LogY ^ 2)) = N3.frac (817347760865409085225) (4962257673216002581704489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4962257673216002581704489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4962257673216002581704489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (817347760865409085225 : Int) * 4962257673216002581704489 = (817347760865409085225 : Int) * 4962257673216002581704489 := rfl
  have hBridge19 : (q11EdgeS002G006082P01LogP0 * (q11EdgeS002G006082P01LogY ^ 2)) = q11EdgeS002G006082P01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G006082P01LogY ^ 2) 0 q11EdgeS002G006082P01LogP0 q11EdgeS002G006082P01LogP1 q11EdgeS002G006082P01LogP0_exact hBridge19
theorem q11EdgeS002G006082P01LogP2_exact : (q11EdgeS002G006082P01LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G006082P01LogP2 := by
  have hBridge1 : q11EdgeS002G006082P01LogP2 = N3.frac (668057362191697955333538576789971313300625) (24624001215391095865948477032891198446068522751121) := rfl
  have hBridge2 : q11EdgeS002G006082P01LogP1 = N3.frac (817347760865409085225) (4962257673216002581704489) := rfl
  have hBridge3 : q11EdgeS002G006082P01LogY = N3.frac (28589294515) (2227612550067) := rfl
  have hInt4 : (2227612550067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2227612550067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4962257673216002581704489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (28589294515 : Int) * (28589294515 : Int) * (4962257673216002581704489 : Int) = (817347760865409085225 : Int) * 2227612550067 * 2227612550067 := rfl
  have hBridge8 : (q11EdgeS002G006082P01LogY * q11EdgeS002G006082P01LogY) = N3.frac (817347760865409085225) (4962257673216002581704489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G006082P01LogY ^ 2) = (q11EdgeS002G006082P01LogY * q11EdgeS002G006082P01LogY) := pow_two q11EdgeS002G006082P01LogY
  have hBridge10 : (q11EdgeS002G006082P01LogY ^ 2) = N3.frac (817347760865409085225) (4962257673216002581704489) := hBridge9.trans hBridge8
  have hInt11 : (4962257673216002581704489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4962257673216002581704489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (24624001215391095865948477032891198446068522751121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (817347760865409085225 : Int) * (817347760865409085225 : Int) * (24624001215391095865948477032891198446068522751121 : Int) = (668057362191697955333538576789971313300625 : Int) * 4962257673216002581704489 * 4962257673216002581704489 := rfl
  have hBridge15 : (q11EdgeS002G006082P01LogP1 * (q11EdgeS002G006082P01LogY ^ 2)) = N3.frac (668057362191697955333538576789971313300625) (24624001215391095865948477032891198446068522751121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (24624001215391095865948477032891198446068522751121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (24624001215391095865948477032891198446068522751121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (668057362191697955333538576789971313300625 : Int) * 24624001215391095865948477032891198446068522751121 = (668057362191697955333538576789971313300625 : Int) * 24624001215391095865948477032891198446068522751121 := rfl
  have hBridge19 : (q11EdgeS002G006082P01LogP1 * (q11EdgeS002G006082P01LogY ^ 2)) = q11EdgeS002G006082P01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G006082P01LogY ^ 2) 1 q11EdgeS002G006082P01LogP1 q11EdgeS002G006082P01LogP2 q11EdgeS002G006082P01LogP1_exact hBridge19
theorem q11EdgeS002G006082P01LogP3_exact : (q11EdgeS002G006082P01LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G006082P01LogP3 := by
  have hBridge1 : q11EdgeS002G006082P01LogP3 = N3.frac (546035189117035925080591637227571572892581541547485756670765625) (122190638976354638991100361202821581650799101098483729320604724167715482169) := rfl
  have hBridge2 : q11EdgeS002G006082P01LogP2 = N3.frac (668057362191697955333538576789971313300625) (24624001215391095865948477032891198446068522751121) := rfl
  have hBridge3 : q11EdgeS002G006082P01LogY = N3.frac (28589294515) (2227612550067) := rfl
  have hInt4 : (2227612550067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2227612550067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4962257673216002581704489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (28589294515 : Int) * (28589294515 : Int) * (4962257673216002581704489 : Int) = (817347760865409085225 : Int) * 2227612550067 * 2227612550067 := rfl
  have hBridge8 : (q11EdgeS002G006082P01LogY * q11EdgeS002G006082P01LogY) = N3.frac (817347760865409085225) (4962257673216002581704489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G006082P01LogY ^ 2) = (q11EdgeS002G006082P01LogY * q11EdgeS002G006082P01LogY) := pow_two q11EdgeS002G006082P01LogY
  have hBridge10 : (q11EdgeS002G006082P01LogY ^ 2) = N3.frac (817347760865409085225) (4962257673216002581704489) := hBridge9.trans hBridge8
  have hInt11 : (24624001215391095865948477032891198446068522751121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4962257673216002581704489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (122190638976354638991100361202821581650799101098483729320604724167715482169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (668057362191697955333538576789971313300625 : Int) * (817347760865409085225 : Int) * (122190638976354638991100361202821581650799101098483729320604724167715482169 : Int) = (546035189117035925080591637227571572892581541547485756670765625 : Int) * 24624001215391095865948477032891198446068522751121 * 4962257673216002581704489 := rfl
  have hBridge15 : (q11EdgeS002G006082P01LogP2 * (q11EdgeS002G006082P01LogY ^ 2)) = N3.frac (546035189117035925080591637227571572892581541547485756670765625) (122190638976354638991100361202821581650799101098483729320604724167715482169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (122190638976354638991100361202821581650799101098483729320604724167715482169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (122190638976354638991100361202821581650799101098483729320604724167715482169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (546035189117035925080591637227571572892581541547485756670765625 : Int) * 122190638976354638991100361202821581650799101098483729320604724167715482169 = (546035189117035925080591637227571572892581541547485756670765625 : Int) * 122190638976354638991100361202821581650799101098483729320604724167715482169 := rfl
  have hBridge19 : (q11EdgeS002G006082P01LogP2 * (q11EdgeS002G006082P01LogY ^ 2)) = q11EdgeS002G006082P01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G006082P01LogY ^ 2) 2 q11EdgeS002G006082P01LogP2 q11EdgeS002G006082P01LogP3 q11EdgeS002G006082P01LogP2_exact hBridge19
theorem q11EdgeS002G006082P01LogP4_exact : (q11EdgeS002G006082P01LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G006082P01LogP4 := by
  have hBridge1 : q11EdgeS002G006082P01LogP4 = N3.frac (446300639178529504718583329550144678518326013646367815906085320657914221031625390625) (606341435855582166381746507146986920114716874489943034272168098154820391160378055283353190506756641) := rfl
  have hBridge2 : q11EdgeS002G006082P01LogP3 = N3.frac (546035189117035925080591637227571572892581541547485756670765625) (122190638976354638991100361202821581650799101098483729320604724167715482169) := rfl
  have hBridge3 : q11EdgeS002G006082P01LogY = N3.frac (28589294515) (2227612550067) := rfl
  have hInt4 : (2227612550067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2227612550067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4962257673216002581704489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (28589294515 : Int) * (28589294515 : Int) * (4962257673216002581704489 : Int) = (817347760865409085225 : Int) * 2227612550067 * 2227612550067 := rfl
  have hBridge8 : (q11EdgeS002G006082P01LogY * q11EdgeS002G006082P01LogY) = N3.frac (817347760865409085225) (4962257673216002581704489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G006082P01LogY ^ 2) = (q11EdgeS002G006082P01LogY * q11EdgeS002G006082P01LogY) := pow_two q11EdgeS002G006082P01LogY
  have hBridge10 : (q11EdgeS002G006082P01LogY ^ 2) = N3.frac (817347760865409085225) (4962257673216002581704489) := hBridge9.trans hBridge8
  have hInt11 : (122190638976354638991100361202821581650799101098483729320604724167715482169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4962257673216002581704489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (606341435855582166381746507146986920114716874489943034272168098154820391160378055283353190506756641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (546035189117035925080591637227571572892581541547485756670765625 : Int) * (817347760865409085225 : Int) * (606341435855582166381746507146986920114716874489943034272168098154820391160378055283353190506756641 : Int) = (446300639178529504718583329550144678518326013646367815906085320657914221031625390625 : Int) * 122190638976354638991100361202821581650799101098483729320604724167715482169 * 4962257673216002581704489 := rfl
  have hBridge15 : (q11EdgeS002G006082P01LogP3 * (q11EdgeS002G006082P01LogY ^ 2)) = N3.frac (446300639178529504718583329550144678518326013646367815906085320657914221031625390625) (606341435855582166381746507146986920114716874489943034272168098154820391160378055283353190506756641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (606341435855582166381746507146986920114716874489943034272168098154820391160378055283353190506756641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (606341435855582166381746507146986920114716874489943034272168098154820391160378055283353190506756641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (446300639178529504718583329550144678518326013646367815906085320657914221031625390625 : Int) * 606341435855582166381746507146986920114716874489943034272168098154820391160378055283353190506756641 = (446300639178529504718583329550144678518326013646367815906085320657914221031625390625 : Int) * 606341435855582166381746507146986920114716874489943034272168098154820391160378055283353190506756641 := rfl
  have hBridge19 : (q11EdgeS002G006082P01LogP3 * (q11EdgeS002G006082P01LogY ^ 2)) = q11EdgeS002G006082P01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G006082P01LogY ^ 2) 3 q11EdgeS002G006082P01LogP3 q11EdgeS002G006082P01LogP4 q11EdgeS002G006082P01LogP3_exact hBridge19
theorem q11EdgeS002G006082P01LogP5_exact : (q11EdgeS002G006082P01LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G006082P01LogP5 := by
  have hBridge1 : q11EdgeS002G006082P01LogP5 = N3.frac (364782828105371958662467528920334080946799303206534390334955245415794416693710243365966135095664541015625) (3008822442663171240548996815231577084813486186851791112488745645552879871911115351793700066186332451418514731221804900261449) := rfl
  have hBridge2 : q11EdgeS002G006082P01LogP4 = N3.frac (446300639178529504718583329550144678518326013646367815906085320657914221031625390625) (606341435855582166381746507146986920114716874489943034272168098154820391160378055283353190506756641) := rfl
  have hBridge3 : q11EdgeS002G006082P01LogY = N3.frac (28589294515) (2227612550067) := rfl
  have hInt4 : (2227612550067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2227612550067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4962257673216002581704489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (28589294515 : Int) * (28589294515 : Int) * (4962257673216002581704489 : Int) = (817347760865409085225 : Int) * 2227612550067 * 2227612550067 := rfl
  have hBridge8 : (q11EdgeS002G006082P01LogY * q11EdgeS002G006082P01LogY) = N3.frac (817347760865409085225) (4962257673216002581704489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G006082P01LogY ^ 2) = (q11EdgeS002G006082P01LogY * q11EdgeS002G006082P01LogY) := pow_two q11EdgeS002G006082P01LogY
  have hBridge10 : (q11EdgeS002G006082P01LogY ^ 2) = N3.frac (817347760865409085225) (4962257673216002581704489) := hBridge9.trans hBridge8
  have hInt11 : (606341435855582166381746507146986920114716874489943034272168098154820391160378055283353190506756641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4962257673216002581704489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3008822442663171240548996815231577084813486186851791112488745645552879871911115351793700066186332451418514731221804900261449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (446300639178529504718583329550144678518326013646367815906085320657914221031625390625 : Int) * (817347760865409085225 : Int) * (3008822442663171240548996815231577084813486186851791112488745645552879871911115351793700066186332451418514731221804900261449 : Int) = (364782828105371958662467528920334080946799303206534390334955245415794416693710243365966135095664541015625 : Int) * 606341435855582166381746507146986920114716874489943034272168098154820391160378055283353190506756641 * 4962257673216002581704489 := rfl
  have hBridge15 : (q11EdgeS002G006082P01LogP4 * (q11EdgeS002G006082P01LogY ^ 2)) = N3.frac (364782828105371958662467528920334080946799303206534390334955245415794416693710243365966135095664541015625) (3008822442663171240548996815231577084813486186851791112488745645552879871911115351793700066186332451418514731221804900261449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3008822442663171240548996815231577084813486186851791112488745645552879871911115351793700066186332451418514731221804900261449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3008822442663171240548996815231577084813486186851791112488745645552879871911115351793700066186332451418514731221804900261449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (364782828105371958662467528920334080946799303206534390334955245415794416693710243365966135095664541015625 : Int) * 3008822442663171240548996815231577084813486186851791112488745645552879871911115351793700066186332451418514731221804900261449 = (364782828105371958662467528920334080946799303206534390334955245415794416693710243365966135095664541015625 : Int) * 3008822442663171240548996815231577084813486186851791112488745645552879871911115351793700066186332451418514731221804900261449 := rfl
  have hBridge19 : (q11EdgeS002G006082P01LogP4 * (q11EdgeS002G006082P01LogY ^ 2)) = q11EdgeS002G006082P01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G006082P01LogY ^ 2) 4 q11EdgeS002G006082P01LogP4 q11EdgeS002G006082P01LogP5 q11EdgeS002G006082P01LogP4_exact hBridge19
theorem q11EdgeS002G006082P01LogP6_exact : (q11EdgeS002G006082P01LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G006082P01LogP6 := by
  have hBridge1 : q11EdgeS002G006082P01LogP6 = N3.frac (298154427754077187956038797490222818257737638538982388182875655523126535381708694421793531478851676182017037053801523681640625) (14930552253449837458432839994248346674140616584970659590611487420849578333576206483832035573152687991686335061626933486729184172766815671180156944561) := rfl
  have hBridge2 : q11EdgeS002G006082P01LogP5 = N3.frac (364782828105371958662467528920334080946799303206534390334955245415794416693710243365966135095664541015625) (3008822442663171240548996815231577084813486186851791112488745645552879871911115351793700066186332451418514731221804900261449) := rfl
  have hBridge3 : q11EdgeS002G006082P01LogY = N3.frac (28589294515) (2227612550067) := rfl
  have hInt4 : (2227612550067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2227612550067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4962257673216002581704489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (28589294515 : Int) * (28589294515 : Int) * (4962257673216002581704489 : Int) = (817347760865409085225 : Int) * 2227612550067 * 2227612550067 := rfl
  have hBridge8 : (q11EdgeS002G006082P01LogY * q11EdgeS002G006082P01LogY) = N3.frac (817347760865409085225) (4962257673216002581704489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G006082P01LogY ^ 2) = (q11EdgeS002G006082P01LogY * q11EdgeS002G006082P01LogY) := pow_two q11EdgeS002G006082P01LogY
  have hBridge10 : (q11EdgeS002G006082P01LogY ^ 2) = N3.frac (817347760865409085225) (4962257673216002581704489) := hBridge9.trans hBridge8
  have hInt11 : (3008822442663171240548996815231577084813486186851791112488745645552879871911115351793700066186332451418514731221804900261449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4962257673216002581704489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (14930552253449837458432839994248346674140616584970659590611487420849578333576206483832035573152687991686335061626933486729184172766815671180156944561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (364782828105371958662467528920334080946799303206534390334955245415794416693710243365966135095664541015625 : Int) * (817347760865409085225 : Int) * (14930552253449837458432839994248346674140616584970659590611487420849578333576206483832035573152687991686335061626933486729184172766815671180156944561 : Int) = (298154427754077187956038797490222818257737638538982388182875655523126535381708694421793531478851676182017037053801523681640625 : Int) * 3008822442663171240548996815231577084813486186851791112488745645552879871911115351793700066186332451418514731221804900261449 * 4962257673216002581704489 := rfl
  have hBridge15 : (q11EdgeS002G006082P01LogP5 * (q11EdgeS002G006082P01LogY ^ 2)) = N3.frac (298154427754077187956038797490222818257737638538982388182875655523126535381708694421793531478851676182017037053801523681640625) (14930552253449837458432839994248346674140616584970659590611487420849578333576206483832035573152687991686335061626933486729184172766815671180156944561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (14930552253449837458432839994248346674140616584970659590611487420849578333576206483832035573152687991686335061626933486729184172766815671180156944561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (14930552253449837458432839994248346674140616584970659590611487420849578333576206483832035573152687991686335061626933486729184172766815671180156944561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (298154427754077187956038797490222818257737638538982388182875655523126535381708694421793531478851676182017037053801523681640625 : Int) * 14930552253449837458432839994248346674140616584970659590611487420849578333576206483832035573152687991686335061626933486729184172766815671180156944561 = (298154427754077187956038797490222818257737638538982388182875655523126535381708694421793531478851676182017037053801523681640625 : Int) * 14930552253449837458432839994248346674140616584970659590611487420849578333576206483832035573152687991686335061626933486729184172766815671180156944561 := rfl
  have hBridge19 : (q11EdgeS002G006082P01LogP5 * (q11EdgeS002G006082P01LogY ^ 2)) = q11EdgeS002G006082P01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G006082P01LogY ^ 2) 5 q11EdgeS002G006082P01LogP5 q11EdgeS002G006082P01LogP6 q11EdgeS002G006082P01LogP5_exact hBridge19
def q11EdgeS002G006082P01LogPositive : QI := ⟨((1552470697287 : Rat) / 1099511627776), ((1552470697289 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G006082P01LogPositive_exact : logPos q11EdgeS002G006082P01LogArgument q11EdgeS002G006082P01LogK = q11EdgeS002G006082P01LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G006082P01LogArgument q11EdgeS002G006082P01LogK q11EdgeS002G006082P01LogDown q11EdgeS002G006082P01LogUp q11EdgeS002G006082P01LogY q11EdgeS002G006082P01LogH0 q11EdgeS002G006082P01LogP6 q11EdgeS002G006082P01LogPositive
    q11EdgeS002G006082P01LogDown_exact q11EdgeS002G006082P01LogUp_exact q11EdgeS002G006082P01LogY_exact q11EdgeS002G006082P01LogH0_exact q11EdgeS002G006082P01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G006082P01LogDown = N3.frac (1128100922291) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G006082P01LogUp = N3.frac (282025230573) (274877906944) := rfl
  have hBridge6 : q11EdgeS002G006082P01LogY = N3.frac (28589294515) (2227612550067) := rfl
  have hBridge7 : q11EdgeS002G006082P01LogH0 = N3.frac (231692049532235777105074957274837768684654450581574688787910354257897293267353813410203455803950552492443473794157987538164348) (231679328085064185522272754772831435530638436387587915661633414707571750137155882088114905096347598759225634304078977320131573) := rfl
  have hBridge8 : q11EdgeS002G006082P01LogP6 = N3.frac (298154427754077187956038797490222818257737638538982388182875655523126535381708694421793531478851676182017037053801523681640625) (14930552253449837458432839994248346674140616584970659590611487420849578333576206483832035573152687991686335061626933486729184172766815671180156944561) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1128100922291 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1128100922290 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G006082P01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2227612550067 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2227612550066 rfl
  have hInt15 : (0 : Int) * 2227612550067 ≤ (28589294515 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 28589294515 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS002G006082P01LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2227612550067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (231679328085064185522272754772831435530638436387587915661633414707571750137155882088114905096347598759225634304078977320131573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (516091778833378962206642393485023979392345796589920280394164538451270849416399971504994412534586568799870740374344963567863751146489965391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (28589294515 : Int) * (231692049532235777105074957274837768684654450581574688787910354257897293267353813410203455803950552492443473794157987538164348 : Int) * (516091778833378962206642393485023979392345796589920280394164538451270849416399971504994412534586568799870740374344963567863751146489965391 : Int) = (6623912240861056618076882054681378767771030248682151810227037489297009981841704806292663104049928445703433784290867192168280347444951220 : Int) * 2227612550067 * 231679328085064185522272754772831435530638436387587915661633414707571750137155882088114905096347598759225634304078977320131573 := rfl
  have hBridge21 : (q11EdgeS002G006082P01LogY * q11EdgeS002G006082P01LogH0) = N3.frac (6623912240861056618076882054681378767771030248682151810227037489297009981841704806292663104049928445703433784290867192168280347444951220) (516091778833378962206642393485023979392345796589920280394164538451270849416399971504994412534586568799870740374344963567863751146489965391) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (516091778833378962206642393485023979392345796589920280394164538451270849416399971504994412534586568799870740374344963567863751146489965391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (516091778833378962206642393485023979392345796589920280394164538451270849416399971504994412534586568799870740374344963567863751146489965391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (6623912240861056618076882054681378767771030248682151810227037489297009981841704806292663104049928445703433784290867192168280347444951220 : Int) * (516091778833378962206642393485023979392345796589920280394164538451270849416399971504994412534586568799870740374344963567863751146489965391 : Int) = (13247824481722113236153764109362757535542060497364303620454074978594019963683409612585326208099856891406867568581734384336560694889902440 : Int) * 1 * 516091778833378962206642393485023979392345796589920280394164538451270849416399971504994412534586568799870740374344963567863751146489965391 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS002G006082P01LogY * q11EdgeS002G006082P01LogH0)) = N3.frac (13247824481722113236153764109362757535542060497364303620454074978594019963683409612585326208099856891406867568581734384336560694889902440) (516091778833378962206642393485023979392345796589920280394164538451270849416399971504994412534586568799870740374344963567863751146489965391) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2227612550067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (14930552253449837458432839994248346674140616584970659590611487420849578333576206483832035573152687991686335061626933486729184172766815671180156944561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (33259485579215985718846236813044545147681037196586203997017045745422622015279365693125220369218117219916005742228164902182193658127582152232967570642808355835587 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (28589294515 : Int) * (298154427754077187956038797490222818257737638538982388182875655523126535381708694421793531478851676182017037053801523681640625 : Int) * (33259485579215985718846236813044545147681037196586203997017045745422622015279365693125220369218117219916005742228164902182193658127582152232967570642808355835587 : Int) = (8524024746012602718518204054214422984143780525791581804158287795374350913639237808760792905970814064369095819078799660890170926513671875 : Int) * 2227612550067 * 14930552253449837458432839994248346674140616584970659590611487420849578333576206483832035573152687991686335061626933486729184172766815671180156944561 := rfl
  have hBridge31 : (q11EdgeS002G006082P01LogY * q11EdgeS002G006082P01LogP6) = N3.frac (8524024746012602718518204054214422984143780525791581804158287795374350913639237808760792905970814064369095819078799660890170926513671875) (33259485579215985718846236813044545147681037196586203997017045745422622015279365693125220369218117219916005742228164902182193658127582152232967570642808355835587) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2227612550067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2227612550067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (4962257673216002581704489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (28589294515 : Int) * (28589294515 : Int) * (4962257673216002581704489 : Int) = (817347760865409085225 : Int) * 2227612550067 * 2227612550067 := rfl
  have hBridge36 : (q11EdgeS002G006082P01LogY * q11EdgeS002G006082P01LogY) = N3.frac (817347760865409085225) (4962257673216002581704489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS002G006082P01LogY ^ 2) = (q11EdgeS002G006082P01LogY * q11EdgeS002G006082P01LogY) := pow_two q11EdgeS002G006082P01LogY
  have hBridge38 : (q11EdgeS002G006082P01LogY ^ 2) = N3.frac (817347760865409085225) (4962257673216002581704489) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (4962257673216002581704489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4962257673216002581704489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 4962257673216002581704489 - (817347760865409085225 : Int) * 1) * (4962257673216002581704489 : Int) = (4961440325455137172619264 : Int) * 1 * 4962257673216002581704489 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS002G006082P01LogY ^ 2)) = N3.frac (4961440325455137172619264) (4962257673216002581704489) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (33259485579215985718846236813044545147681037196586203997017045745422622015279365693125220369218117219916005742228164902182193658127582152232967570642808355835587 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (4962257673216002581704489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (33254007313503901196479963289371622638794450195290992228095584717670853579778417115618651194720058602570486871135785940091738068595573945399695722589838651686912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (4961440325455137172619264 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (8524024746012602718518204054214422984143780525791581804158287795374350913639237808760792905970814064369095819078799660890170926513671875 : Int) * 4962257673216002581704489 * (33254007313503901196479963289371622638794450195290992228095584717670853579778417115618651194720058602570486871135785940091738068595573945399695722589838651686912 : Int) = (8524024746012602718518204054214422984143780525791581804158287795374350913639237808760792905970814064369095819078799660890170926513671875 : Int) * 33259485579215985718846236813044545147681037196586203997017045745422622015279365693125220369218117219916005742228164902182193658127582152232967570642808355835587 * (4961440325455137172619264 : Int) := rfl
  have hBridge49 : ((q11EdgeS002G006082P01LogY * q11EdgeS002G006082P01LogP6) / ((1 : Rat) - (q11EdgeS002G006082P01LogY ^ 2))) = N3.frac (8524024746012602718518204054214422984143780525791581804158287795374350913639237808760792905970814064369095819078799660890170926513671875) (33254007313503901196479963289371622638794450195290992228095584717670853579778417115618651194720058602570486871135785940091738068595573945399695722589838651686912) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (33254007313503901196479963289371622638794450195290992228095584717670853579778417115618651194720058602570486871135785940091738068595573945399695722589838651686912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (16627003656751950598239981644685811319397225097645496114047792358835426789889208557809325597360029301285243435567892970045869034297786972699847861294919325843456 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (8524024746012602718518204054214422984143780525791581804158287795374350913639237808760792905970814064369095819078799660890170926513671875 : Int) * (16627003656751950598239981644685811319397225097645496114047792358835426789889208557809325597360029301285243435567892970045869034297786972699847861294919325843456 : Int) = (8524024746012602718518204054214422984143780525791581804158287795374350913639237808760792905970814064369095819078799660890170926513671875 : Int) * 1 * 33254007313503901196479963289371622638794450195290992228095584717670853579778417115618651194720058602570486871135785940091738068595573945399695722589838651686912 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS002G006082P01LogY * q11EdgeS002G006082P01LogP6) / ((1 : Rat) - (q11EdgeS002G006082P01LogY ^ 2)))) = N3.frac (8524024746012602718518204054214422984143780525791581804158287795374350913639237808760792905970814064369095819078799660890170926513671875) (16627003656751950598239981644685811319397225097645496114047792358835426789889208557809325597360029301285243435567892970045869034297786972699847861294919325843456) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS002G006082P01LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS002G006082P01LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS002G006082P01LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS002G006082P01LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((282025230573 : Int) * 1099511627776 - (1128100922291 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS002G006082P01LogUp - q11EdgeS002G006082P01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1128100922291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1128100922291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1128100922291 : Int) = (1 : Int) * 1099511627776 * (1128100922291 : Int) := rfl
  have hBridge76 : ((q11EdgeS002G006082P01LogUp - q11EdgeS002G006082P01LogDown) / q11EdgeS002G006082P01LogDown) = N3.frac (1) (1128100922291) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (516091778833378962206642393485023979392345796589920280394164538451270849416399971504994412534586568799870740374344963567863751146489965391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (16627003656751950598239981644685811319397225097645496114047792358835426789889208557809325597360029301285243435567892970045869034297786972699847861294919325843456 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (60965680074757152193546599363847974837789825358033485751508571982396564896260431378634193856986774104712559263748940890168186459091885566566108824748037528092672 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((13247824481722113236153764109362757535542060497364303620454074978594019963683409612585326208099856891406867568581734384336560694889902440 : Int) * 16627003656751950598239981644685811319397225097645496114047792358835426789889208557809325597360029301285243435567892970045869034297786972699847861294919325843456 - (8524024746012602718518204054214422984143780525791581804158287795374350913639237808760792905970814064369095819078799660890170926513671875 : Int) * 516091778833378962206642393485023979392345796589920280394164538451270849416399971504994412534586568799870740374344963567863751146489965391) * (60965680074757152193546599363847974837789825358033485751508571982396564896260431378634193856986774104712559263748940890168186459091885566566108824748037528092672 : Int) = (1564959300194473700762749750974646772242412777287075827648523938632655897783956635213796053221081312250302890063832931239608019981260660920106116279407550455605 : Int) * 516091778833378962206642393485023979392345796589920280394164538451270849416399971504994412534586568799870740374344963567863751146489965391 * 16627003656751950598239981644685811319397225097645496114047792358835426789889208557809325597360029301285243435567892970045869034297786972699847861294919325843456 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS002G006082P01LogY * q11EdgeS002G006082P01LogH0)) - ((2 : Rat) * ((q11EdgeS002G006082P01LogY * q11EdgeS002G006082P01LogP6) / ((1 : Rat) - (q11EdgeS002G006082P01LogY ^ 2))))) = N3.frac (1564959300194473700762749750974646772242412777287075827648523938632655897783956635213796053221081312250302890063832931239608019981260660920106116279407550455605) (60965680074757152193546599363847974837789825358033485751508571982396564896260431378634193856986774104712559263748940890168186459091885566566108824748037528092672) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS002G006082P01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (60965680074757152193546599363847974837789825358033485751508571982396564896260431378634193856986774104712559263748940890168186459091885566566108824748037528092672 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (29070701634768081757329272920536029261488831213967078090433393469999582718019691170994851044171702434879569656252356000026791791482870848925642406820315136000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((1564959300194473700762749750974646772242412777287075827648523938632655897783956635213796053221081312250302890063832931239608019981260660920106116279407550455605 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 60965680074757152193546599363847974837789825358033485751508571982396564896260431378634193856986774104712559263748940890168186459091885566566108824748037528092672) * (29070701634768081757329272920536029261488831213967078090433393469999582718019691170994851044171702434879569656252356000026791791482870848925642406820315136000000000000000000000 : Int) = (41046780495486061736532916735913803048175974752952569058009207125203175222046614152264756683995691286287790758726433016216681097007393600286492490760551790636675811954821637049 : Int) * 60965680074757152193546599363847974837789825358033485751508571982396564896260431378634193856986774104712559263748940890168186459091885566566108824748037528092672 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS002G006082P01LogY * q11EdgeS002G006082P01LogH0)) - ((2 : Rat) * ((q11EdgeS002G006082P01LogY * q11EdgeS002G006082P01LogP6) / ((1 : Rat) - (q11EdgeS002G006082P01LogY ^ 2))))) + ((q11EdgeS002G006082P01LogK : Rat) * L2.lo)) = N3.frac (41046780495486061736532916735913803048175974752952569058009207125203175222046614152264756683995691286287790758726433016216681097007393600286492490760551790636675811954821637049) (29070701634768081757329272920536029261488831213967078090433393469999582718019691170994851044171702434879569656252356000026791791482870848925642406820315136000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (516091778833378962206642393485023979392345796589920280394164538451270849416399971504994412534586568799870740374344963567863751146489965391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (16627003656751950598239981644685811319397225097645496114047792358835426789889208557809325597360029301285243435567892970045869034297786972699847861294919325843456 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (182897040224271456580639798091543924513369476074100457254525715947189694688781294135902581570960322314137677791246822670504559377275656699698326474244112584278016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((13247824481722113236153764109362757535542060497364303620454074978594019963683409612585326208099856891406867568581734384336560694889902440 : Int) * 16627003656751950598239981644685811319397225097645496114047792358835426789889208557809325597360029301285243435567892970045869034297786972699847861294919325843456 + (8524024746012602718518204054214422984143780525791581804158287795374350913639237808760792905970814064369095819078799660890170926513671875 : Int) * 516091778833378962206642393485023979392345796589920280394164538451270849416399971504994412534586568799870740374344963567863751146489965391) * (182897040224271456580639798091543924513369476074100457254525715947189694688781294135902581570960322314137677791246822670504559377275656699698326474244112584278016 : Int) = (4694877900583421102288436781468352593987045732350420200251222979069535108151561387972886395383343999982701407635430151628240180051801716352857932598605952148065 : Int) * 516091778833378962206642393485023979392345796589920280394164538451270849416399971504994412534586568799870740374344963567863751146489965391 * 16627003656751950598239981644685811319397225097645496114047792358835426789889208557809325597360029301285243435567892970045869034297786972699847861294919325843456 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS002G006082P01LogY * q11EdgeS002G006082P01LogH0)) + ((2 : Rat) * ((q11EdgeS002G006082P01LogY * q11EdgeS002G006082P01LogP6) / ((1 : Rat) - (q11EdgeS002G006082P01LogY ^ 2))))) = N3.frac (4694877900583421102288436781468352593987045732350420200251222979069535108151561387972886395383343999982701407635430151628240180051801716352857932598605952148065) (182897040224271456580639798091543924513369476074100457254525715947189694688781294135902581570960322314137677791246822670504559377275656699698326474244112584278016) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (182897040224271456580639798091543924513369476074100457254525715947189694688781294135902581570960322314137677791246822670504559377275656699698326474244112584278016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1128100922291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (182897040224271456580639798091543924513369476074100457254525715947189694688781294135902581570960322314137677791246822670504559377275656699698326474244112584278016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((4694877900583421102288436781468352593987045732350420200251222979069535108151561387972886395383343999982701407635430151628240180051801716352857932598605952148065 : Int) * 1128100922291 + (1 : Int) * 182897040224271456580639798091543924513369476074100457254525715947189694688781294135902581570960322314137677791246822670504559377275656699698326474244112584278016) * (182897040224271456580639798091543924513369476074100457254525715947189694688781294135902581570960322314137677791246822670504559377275656699698326474244112584278016 : Int) = (4694877900745549362810408177187809440541402136081869116297981446912467162598456403315081856040297263708326589395525149493208841332444370543161523477436899091041 : Int) * 182897040224271456580639798091543924513369476074100457254525715947189694688781294135902581570960322314137677791246822670504559377275656699698326474244112584278016 * 1128100922291 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS002G006082P01LogY * q11EdgeS002G006082P01LogH0)) + ((2 : Rat) * ((q11EdgeS002G006082P01LogY * q11EdgeS002G006082P01LogP6) / ((1 : Rat) - (q11EdgeS002G006082P01LogY ^ 2))))) + ((q11EdgeS002G006082P01LogUp - q11EdgeS002G006082P01LogDown) / q11EdgeS002G006082P01LogDown)) = N3.frac (4694877900745549362810408177187809440541402136081869116297981446912467162598456403315081856040297263708326589395525149493208841332444370543161523477436899091041) (182897040224271456580639798091543924513369476074100457254525715947189694688781294135902581570960322314137677791246822670504559377275656699698326474244112584278016) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS002G006082P01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (182897040224271456580639798091543924513369476074100457254525715947189694688781294135902581570960322314137677791246822670504559377275656699698326474244112584278016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (87212104904304245271987818761608087784466493641901234271300180409998748154059073512984553132515107304638708968757068000080375374448612546776927220460945408000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((4694877900745549362810408177187809440541402136081869116297981446912467162598456403315081856040297263708326589395525149493208841332444370543161523477436899091041 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 182897040224271456580639798091543924513369476074100457254525715947189694688781294135902581570960322314137677791246822670504559377275656699698326474244112584278016) * (87212104904304245271987818761608087784466493641901234271300180409998748154059073512984553132515107304638708968757068000080375374448612546776927220460945408000000000000000000000 : Int) = (123140341486535493988784976577938901761646494300706714533713113215572818924690313729056878144178110042806750287094076327742193090832187911991075131103603214090099577964078208213 : Int) * 182897040224271456580639798091543924513369476074100457254525715947189694688781294135902581570960322314137677791246822670504559377275656699698326474244112584278016 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS002G006082P01LogY * q11EdgeS002G006082P01LogH0)) + ((2 : Rat) * ((q11EdgeS002G006082P01LogY * q11EdgeS002G006082P01LogP6) / ((1 : Rat) - (q11EdgeS002G006082P01LogY ^ 2))))) + ((q11EdgeS002G006082P01LogUp - q11EdgeS002G006082P01LogDown) / q11EdgeS002G006082P01LogDown)) + ((q11EdgeS002G006082P01LogK : Rat) * L2.hi)) = N3.frac (123140341486535493988784976577938901761646494300706714533713113215572818924690313729056878144178110042806750287094076327742193090832187911991075131103603214090099577964078208213) (87212104904304245271987818761608087784466493641901234271300180409998748154059073512984553132515107304638708968757068000080375374448612546776927220460945408000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (29070701634768081757329272920536029261488831213967078090433393469999582718019691170994851044171702434879569656252356000026791791482870848925642406820315136000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1552470697287 : Int) * 29070701634768081757329272920536029261488831213967078090433393469999582718019691170994851044171702434879569656252356000026791791482870848925642406820315136000000000000000000000 ≤ (41046780495486061736532916735913803048175974752952569058009207125203175222046614152264756683995691286287790758726433016216681097007393600286492490760551790636675811954821637049 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5312871922535873108362018936835097804238250575643491827395925273158316675246988504735657525306831409608423740480794889908285209968756330983375867882741376052418723491059073024 rfl
  have hInt114 : (41046780495486061736532916735913803048175974752952569058009207125203175222046614152264756683995691286287790758726433016216681097007393600286492490760551790636675811954821637049 : Int) * 1099511627776 < ((1552470697287 : Int)+1) * 29070701634768081757329272920536029261488831213967078090433393469999582718019691170994851044171702434879569656252356000026791791482870848925642406820315136000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23757829712232208648967253983700931457250580638323586263037468196841266042772702666259193518864871025271145915771561110118506581514114517942266538937573759947581276508940926975 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS002G006082P01LogY * q11EdgeS002G006082P01LogH0)) - ((2 : Rat) * ((q11EdgeS002G006082P01LogY * q11EdgeS002G006082P01LogP6) / ((1 : Rat) - (q11EdgeS002G006082P01LogY ^ 2))))) + ((q11EdgeS002G006082P01LogK : Rat) * L2.lo))) = N3.frac (1552470697287) 1099511627776 := root129_rdn_cert (1552470697287 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (87212104904304245271987818761608087784466493641901234271300180409998748154059073512984553132515107304638708968757068000080375374448612546776927220460945408000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1552470697289 : Int)-1) * 87212104904304245271987818761608087784466493641901234271300180409998748154059073512984553132515107304638708968757068000080375374448612546776927220460945408000000000000000000000 < (123140341486535493988784976577938901761646494300706714533713113215572818924690313729056878144178110042806750287094076327742193090832187911991075131103603214090099577964078208213 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13728412507726478987759320090678475139118780942628293580093454207952100689067793985338488407104298321178423199795194561977934549895927645003758893569152189214250767645082124287 rfl
  have hInt118 : (123140341486535493988784976577938901761646494300706714533713113215572818924690313729056878144178110042806750287094076327742193090832187911991075131103603214090099577964078208213 : Int) * 1099511627776 ≤ (1552470697289 : Int) * 87212104904304245271987818761608087784466493641901234271300180409998748154059073512984553132515107304638708968757068000080375374448612546776927220460945408000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 73483692396577766284228498670929612645347712699272940691206726202046647464991279527646064725410808983460285768961873438102440824552684901773168326891793218785749232354917875712 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS002G006082P01LogY * q11EdgeS002G006082P01LogH0)) + ((2 : Rat) * ((q11EdgeS002G006082P01LogY * q11EdgeS002G006082P01LogP6) / ((1 : Rat) - (q11EdgeS002G006082P01LogY ^ 2))))) + ((q11EdgeS002G006082P01LogUp - q11EdgeS002G006082P01LogDown) / q11EdgeS002G006082P01LogDown)) + ((q11EdgeS002G006082P01LogK : Rat) * L2.hi))) = N3.frac (1552470697289) 1099511627776 := root129_rup_cert (1552470697289 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS002G006082P01LogPositive.lo = N3.frac (1552470697287) (1099511627776) := rfl
  have hBridge121 : q11EdgeS002G006082P01LogPositive.hi = N3.frac (1552470697289) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1552470697287 : Int) * 1099511627776 = (1552470697287 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS002G006082P01LogY * q11EdgeS002G006082P01LogH0)) - ((2 : Rat) * ((q11EdgeS002G006082P01LogY * q11EdgeS002G006082P01LogP6) / ((1 : Rat) - (q11EdgeS002G006082P01LogY ^ 2))))) + ((q11EdgeS002G006082P01LogK : Rat) * L2.lo))) = q11EdgeS002G006082P01LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1552470697289 : Int) * 1099511627776 = (1552470697289 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS002G006082P01LogY * q11EdgeS002G006082P01LogH0)) + ((2 : Rat) * ((q11EdgeS002G006082P01LogY * q11EdgeS002G006082P01LogP6) / ((1 : Rat) - (q11EdgeS002G006082P01LogY ^ 2))))) + ((q11EdgeS002G006082P01LogUp - q11EdgeS002G006082P01LogDown) / q11EdgeS002G006082P01LogDown)) + ((q11EdgeS002G006082P01LogK : Rat) * L2.hi))) = q11EdgeS002G006082P01LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS002G006082P01LogValue : QI := ⟨((1552470697287 : Rat) / 1099511627776), ((1552470697289 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G006082P01LogValue_exact : logI q11EdgeS002G006082P01LogArgument = q11EdgeS002G006082P01LogValue := by
  refine q11LogI082_exact q11EdgeS002G006082P01LogArgument q11EdgeS002G006082P01LogK q11EdgeS002G006082P01LogPositive q11EdgeS002G006082P01LogValue q11EdgeS002G006082P01LogK_exact q11EdgeS002G006082P01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G006082P01LogArgument = N3.frac (1617313292801516527652494589105439145256209) (394081490417644418386395322020868506250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (394081490417644418386395322020868506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 394081490417644418386395322020868506249999 rfl
  have hInt7 : (0 : Int) * 394081490417644418386395322020868506250000 < (1617313292801516527652494589105439145256209 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1617313292801516527652494589105439145256208 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G006082P01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G006082P01LogPositive.lo = N3.frac (1552470697287) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G006082P01LogPositive.hi = N3.frac (1552470697289) (1099511627776) := rfl
  have hBridge11 : q11EdgeS002G006082P01LogValue.lo = N3.frac (1552470697287) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G006082P01LogValue.hi = N3.frac (1552470697289) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1552470697287 : Int) * 1099511627776 = (1552470697287 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G006082P01LogPositive.lo = q11EdgeS002G006082P01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1552470697289 : Int) * 1099511627776 = (1552470697289 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS002G006082P01LogPositive.hi = q11EdgeS002G006082P01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G006082P01AtanMagnitude : Rat := ((1268175919515066641047 : Rat) / 95095372987500000000)
def q11EdgeS002G006082P01AtanReduced : Rat := ((95095372987500000000 : Rat) / 1268175919515066641047)
def q11EdgeS002G006082P01AtanRatio : Rat := ((95095372987500000000 : Rat) / 1268175919515066641047)
def q11EdgeS002G006082P01AtanDown : Rat := ((82447921253 : Rat) / 1099511627776)
def q11EdgeS002G006082P01AtanUp : Rat := ((41223960627 : Rat) / 549755813888)
def q11EdgeS002G006082P01AtanIndex : Nat := 0
theorem q11EdgeS002G006082P01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G006082P01AtanArgument = q11EdgeS002G006082P01AtanMagnitude := by
  have hBridge1 : q11EdgeS002G006082P01AtanArgument = N3.frac (1268175919515066641047) (95095372987500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (95095372987500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 95095372987499999999 rfl
  have hInt5 : (0 : Int) * 95095372987500000000 ≤ (1268175919515066641047 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1268175919515066641047 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G006082P01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G006082P01AtanMagnitude = N3.frac (1268175919515066641047) (95095372987500000000) := rfl
  have hInt8 : (95095372987500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (95095372987500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1268175919515066641047 : Int) * 95095372987500000000 = (1268175919515066641047 : Int) * 95095372987500000000 := rfl
  have hBridge11 : q11EdgeS002G006082P01AtanArgument = q11EdgeS002G006082P01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G006082P01AtanReduced_exact : q11AtanPArg082 q11EdgeS002G006082P01AtanMagnitude = q11EdgeS002G006082P01AtanReduced := by
  have hBridge1 : q11EdgeS002G006082P01AtanMagnitude = N3.frac (1268175919515066641047) (95095372987500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (95095372987500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 95095372987499999999 rfl
  have hInt5 : (1 : Int) * 95095372987500000000 < (1268175919515066641047 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1173080546527566641046 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G006082P01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (95095372987500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1268175919515066641047 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1268175919515066641047 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 95095372987500000000 * (1268175919515066641047 : Int) = (95095372987500000000 : Int) * 1 * (1268175919515066641047 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G006082P01AtanMagnitude) = N3.frac (95095372987500000000) (1268175919515066641047) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G006082P01AtanReduced = N3.frac (95095372987500000000) (1268175919515066641047) := rfl
  have hInt14 : (1268175919515066641047 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1268175919515066641047 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (95095372987500000000 : Int) * 1268175919515066641047 = (95095372987500000000 : Int) * 1268175919515066641047 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G006082P01AtanMagnitude) = q11EdgeS002G006082P01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G006082P01AtanIndex_exact : atIdx q11EdgeS002G006082P01AtanReduced = q11EdgeS002G006082P01AtanIndex := by
  have hBridge1 : q11EdgeS002G006082P01AtanReduced = N3.frac (95095372987500000000) (1268175919515066641047) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (1268175919515066641047 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1268175919515066641046 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (95095372987500000000 : Int) * 8 < (1 : Int) * 1268175919515066641047 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 507412935615066641046 rfl
  have hBridge13 : q11EdgeS002G006082P01AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G006082P01AtanIndex]
theorem q11EdgeS002G006082P01AtanRatio_exact : (q11EdgeS002G006082P01AtanReduced - (q11EdgeS002G006082P01AtanIndex : Rat) / 4) / (1 + q11EdgeS002G006082P01AtanReduced * ((q11EdgeS002G006082P01AtanIndex : Rat) / 4)) = q11EdgeS002G006082P01AtanRatio := by
  have hBridge1 : q11EdgeS002G006082P01AtanReduced = N3.frac (95095372987500000000) (1268175919515066641047) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G006082P01AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G006082P01AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G006082P01AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G006082P01AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1268175919515066641047 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1268175919515066641047 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((95095372987500000000 : Int) * 1 - (0 : Int) * 1268175919515066641047) * (1268175919515066641047 : Int) = (95095372987500000000 : Int) * 1268175919515066641047 * 1 := rfl
  have hBridge16 : (q11EdgeS002G006082P01AtanReduced - ((q11EdgeS002G006082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (95095372987500000000) (1268175919515066641047) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1268175919515066641047 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (95095372987500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1268175919515066641047 * 1 := rfl
  have hBridge22 : (q11EdgeS002G006082P01AtanReduced * ((q11EdgeS002G006082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G006082P01AtanReduced * ((q11EdgeS002G006082P01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1268175919515066641047 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1268175919515066641047 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (95095372987500000000 : Int) * 1 * (1268175919515066641047 : Int) = (95095372987500000000 : Int) * 1268175919515066641047 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G006082P01AtanReduced - ((q11EdgeS002G006082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G006082P01AtanReduced * ((q11EdgeS002G006082P01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (95095372987500000000) (1268175919515066641047) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G006082P01AtanRatio = N3.frac (95095372987500000000) (1268175919515066641047) := rfl
  have hInt35 : (1268175919515066641047 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (1268175919515066641047 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (95095372987500000000 : Int) * 1268175919515066641047 = (95095372987500000000 : Int) * 1268175919515066641047 := rfl
  have hBridge38 : ((q11EdgeS002G006082P01AtanReduced - ((q11EdgeS002G006082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G006082P01AtanReduced * ((q11EdgeS002G006082P01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G006082P01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G006082P01AtanDown_exact : rdn q11EdgeS002G006082P01AtanRatio = q11EdgeS002G006082P01AtanDown := by
  have hBridge1 : q11EdgeS002G006082P01AtanRatio = N3.frac (95095372987500000000) (1268175919515066641047) := rfl
  have hInt2 : 0 < (1268175919515066641047 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (82447921253 : Int) * 1268175919515066641047 ≤ (95095372987500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 322904732709726528109 rfl
  have hInt4 : (95095372987500000000 : Int) * 1099511627776 < ((82447921253 : Int)+1) * 1268175919515066641047 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 945271186805340112937 rfl
  have hBridge5 : (rdn q11EdgeS002G006082P01AtanRatio) = N3.frac (82447921253) 1099511627776 := root129_rdn_cert (82447921253 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G006082P01AtanDown = N3.frac (82447921253) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (82447921253 : Int) * 1099511627776 = (82447921253 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G006082P01AtanRatio) = q11EdgeS002G006082P01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G006082P01AtanUp_exact : rup q11EdgeS002G006082P01AtanRatio = q11EdgeS002G006082P01AtanUp := by
  have hBridge1 : q11EdgeS002G006082P01AtanRatio = N3.frac (95095372987500000000) (1268175919515066641047) := rfl
  have hInt2 : 0 < (1268175919515066641047 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((82447921254 : Int)-1) * 1268175919515066641047 < (95095372987500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 322904732709726528108 rfl
  have hInt4 : (95095372987500000000 : Int) * 1099511627776 ≤ (82447921254 : Int) * 1268175919515066641047 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 945271186805340112938 rfl
  have hBridge5 : (rup q11EdgeS002G006082P01AtanRatio) = N3.frac (82447921254) 1099511627776 := root129_rup_cert (82447921254 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G006082P01AtanUp = N3.frac (41223960627) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (82447921254 : Int) * 549755813888 = (41223960627 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G006082P01AtanRatio) = q11EdgeS002G006082P01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G006082P01AtanH0 : Rat := ((8930781911215506879884558168114896300277051582501686486520030733784409762451800813167688373172050788296173831413222418714973 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS002G006082P01AtanH1 : Rat := ((2458775085351800868212907160266539532493763017302229788723640773584166800082079471653405696856684763 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS002G006082P01AtanH2 : Rat := ((1219528702466720871278414416964465785443516593919241957364291341303854765613 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS002G006082P01AtanH3 : Rat := ((144058797502218611889701087002228963494198250759759 : Rat) / (693 * 2 ^ 160))
def q11EdgeS002G006082P01AtanH4 : Rat := ((13237005078290452919957855 : Rat) / (99 * 2 ^ 80))
def q11EdgeS002G006082P01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G006082P01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G006082P01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G006082P01AtanP1 : Rat := ((6797659718940889090009 : Rat) / (1 * 2 ^ 80))
def q11EdgeS002G006082P01AtanP2 : Rat := ((46208177654511527257404983394621964103620081 : Rat) / (1 * 2 ^ 160))
def q11EdgeS002G006082P01AtanP3 : Rat := ((314107467927737500028648431708701197558167818139616519394748870729 : Rat) / (1 * 2 ^ 240))
def q11EdgeS002G006082P01AtanP4 : Rat := ((2135195682150898428486327379582291675080102189989413965111742929526061758855289186446561 : Rat) / (1 * 2 ^ 320))
def q11EdgeS002G006082P01AtanP5 : Rat := ((14514333680613676167201116168147328517292399020911555808788620015787807128312545159887666309482040715597509049 : Rat) / (1 * 2 ^ 400))
def q11EdgeS002G006082P01AtanP6 : Rat := ((98663501407974642210519241594491678875248444212112743097469308964732843242972918609619852792217213379444286220554615643820752991441 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS002G006082P01AtanH6_exact : hsum (-q11EdgeS002G006082P01AtanDown ^ 2) 6 0 = q11EdgeS002G006082P01AtanH6 := by
  have hBridge1 : q11EdgeS002G006082P01AtanDown = N3.frac (82447921253) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (82447921253 : Int) * (82447921253 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6797659718940889090009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G006082P01AtanDown * q11EdgeS002G006082P01AtanDown) = N3.frac (6797659718940889090009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G006082P01AtanDown ^ 2) = (q11EdgeS002G006082P01AtanDown * q11EdgeS002G006082P01AtanDown) := pow_two q11EdgeS002G006082P01AtanDown
  have hBridge8 : (q11EdgeS002G006082P01AtanDown ^ 2) = N3.frac (6797659718940889090009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G006082P01AtanDown ^ 2)) = N3.frac (-6797659718940889090009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6797659718940889090009) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G006082P01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G006082P01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G006082P01AtanH5_exact : hsum (-q11EdgeS002G006082P01AtanDown ^ 2) 5 1 = q11EdgeS002G006082P01AtanH5 := by
  have hBridge1 : q11EdgeS002G006082P01AtanDown = N3.frac (82447921253) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (82447921253 : Int) * (82447921253 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6797659718940889090009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G006082P01AtanDown * q11EdgeS002G006082P01AtanDown) = N3.frac (6797659718940889090009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G006082P01AtanDown ^ 2) = (q11EdgeS002G006082P01AtanDown * q11EdgeS002G006082P01AtanDown) := pow_two q11EdgeS002G006082P01AtanDown
  have hBridge8 : (q11EdgeS002G006082P01AtanDown ^ 2) = N3.frac (6797659718940889090009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G006082P01AtanDown ^ 2)) = N3.frac (-6797659718940889090009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6797659718940889090009) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G006082P01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G006082P01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-6797659718940889090009 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G006082P01AtanDown ^ 2)) * q11EdgeS002G006082P01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G006082P01AtanDown ^ 2)) * q11EdgeS002G006082P01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G006082P01AtanDown ^ 2)) * q11EdgeS002G006082P01AtanH6)) = q11EdgeS002G006082P01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G006082P01AtanDown ^ 2) 5 0 q11EdgeS002G006082P01AtanH6 q11EdgeS002G006082P01AtanH5 q11EdgeS002G006082P01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_ddb3300083865638 : q11EdgeS002G006082P01AtanH4 = N3.frac (13237005078290452919957855) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G006082P01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G006082P01AtanH4_exact : hsum (-q11EdgeS002G006082P01AtanDown ^ 2) 4 2 = q11EdgeS002G006082P01AtanH4 := by
  have hBridge1 : q11EdgeS002G006082P01AtanDown = N3.frac (82447921253) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (82447921253 : Int) * (82447921253 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6797659718940889090009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G006082P01AtanDown * q11EdgeS002G006082P01AtanDown) = N3.frac (6797659718940889090009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G006082P01AtanDown ^ 2) = (q11EdgeS002G006082P01AtanDown * q11EdgeS002G006082P01AtanDown) := pow_two q11EdgeS002G006082P01AtanDown
  have hBridge8 : (q11EdgeS002G006082P01AtanDown ^ 2) = N3.frac (6797659718940889090009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G006082P01AtanDown ^ 2)) = N3.frac (-6797659718940889090009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6797659718940889090009) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G006082P01AtanH4 = N3.frac (13237005078290452919957855) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ddb3300083865638
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G006082P01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-6797659718940889090009 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-6797659718940889090009 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G006082P01AtanDown ^ 2)) * q11EdgeS002G006082P01AtanH5) = N3.frac (-6797659718940889090009) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-6797659718940889090009 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13237005078290452919957855 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G006082P01AtanDown ^ 2)) * q11EdgeS002G006082P01AtanH5)) = N3.frac (13237005078290452919957855) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13237005078290452919957855 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13237005078290452919957855 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G006082P01AtanDown ^ 2)) * q11EdgeS002G006082P01AtanH5)) = q11EdgeS002G006082P01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G006082P01AtanDown ^ 2) 4 1 q11EdgeS002G006082P01AtanH5 q11EdgeS002G006082P01AtanH4 q11EdgeS002G006082P01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_f2135225490ed3cf : q11EdgeS002G006082P01AtanH3 = N3.frac (144058797502218611889701087002228963494198250759759) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G006082P01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G006082P01AtanH3_exact : hsum (-q11EdgeS002G006082P01AtanDown ^ 2) 3 3 = q11EdgeS002G006082P01AtanH3 := by
  have hBridge1 : q11EdgeS002G006082P01AtanDown = N3.frac (82447921253) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (82447921253 : Int) * (82447921253 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6797659718940889090009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G006082P01AtanDown * q11EdgeS002G006082P01AtanDown) = N3.frac (6797659718940889090009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G006082P01AtanDown ^ 2) = (q11EdgeS002G006082P01AtanDown * q11EdgeS002G006082P01AtanDown) := pow_two q11EdgeS002G006082P01AtanDown
  have hBridge8 : (q11EdgeS002G006082P01AtanDown ^ 2) = N3.frac (6797659718940889090009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G006082P01AtanDown ^ 2)) = N3.frac (-6797659718940889090009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6797659718940889090009) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G006082P01AtanH3 = N3.frac (144058797502218611889701087002228963494198250759759) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_f2135225490ed3cf
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G006082P01AtanH4 = N3.frac (13237005078290452919957855) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ddb3300083865638
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-6797659718940889090009 : Int) * (13237005078290452919957855 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-89980656220111001780530205240436493105581570695 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G006082P01AtanDown ^ 2)) * q11EdgeS002G006082P01AtanH4) = N3.frac (-89980656220111001780530205240436493105581570695) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-89980656220111001780530205240436493105581570695 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144058797502218611889701087002228963494198250759759 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G006082P01AtanDown ^ 2)) * q11EdgeS002G006082P01AtanH4)) = N3.frac (144058797502218611889701087002228963494198250759759) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144058797502218611889701087002228963494198250759759 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144058797502218611889701087002228963494198250759759 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G006082P01AtanDown ^ 2)) * q11EdgeS002G006082P01AtanH4)) = q11EdgeS002G006082P01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G006082P01AtanDown ^ 2) 3 2 q11EdgeS002G006082P01AtanH4 q11EdgeS002G006082P01AtanH3 q11EdgeS002G006082P01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_7406b7c3cc5288f1 : q11EdgeS002G006082P01AtanH2 = N3.frac (1219528702466720871278414416964465785443516593919241957364291341303854765613) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G006082P01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G006082P01AtanH2_exact : hsum (-q11EdgeS002G006082P01AtanDown ^ 2) 2 4 = q11EdgeS002G006082P01AtanH2 := by
  have hBridge1 : q11EdgeS002G006082P01AtanDown = N3.frac (82447921253) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (82447921253 : Int) * (82447921253 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6797659718940889090009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G006082P01AtanDown * q11EdgeS002G006082P01AtanDown) = N3.frac (6797659718940889090009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G006082P01AtanDown ^ 2) = (q11EdgeS002G006082P01AtanDown * q11EdgeS002G006082P01AtanDown) := pow_two q11EdgeS002G006082P01AtanDown
  have hBridge8 : (q11EdgeS002G006082P01AtanDown ^ 2) = N3.frac (6797659718940889090009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G006082P01AtanDown ^ 2)) = N3.frac (-6797659718940889090009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6797659718940889090009) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G006082P01AtanH2 = N3.frac (1219528702466720871278414416964465785443516593919241957364291341303854765613) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_7406b7c3cc5288f1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G006082P01AtanH3 = N3.frac (144058797502218611889701087002228963494198250759759) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_f2135225490ed3cf
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-6797659718940889090009 : Int) * (144058797502218611889701087002228963494198250759759 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-979262684939893824562150210075349204985949323112396122796351238386147831 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G006082P01AtanDown ^ 2)) * q11EdgeS002G006082P01AtanH3) = N3.frac (-979262684939893824562150210075349204985949323112396122796351238386147831) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-979262684939893824562150210075349204985949323112396122796351238386147831 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1219528702466720871278414416964465785443516593919241957364291341303854765613 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G006082P01AtanDown ^ 2)) * q11EdgeS002G006082P01AtanH3)) = N3.frac (1219528702466720871278414416964465785443516593919241957364291341303854765613) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1219528702466720871278414416964465785443516593919241957364291341303854765613 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1219528702466720871278414416964465785443516593919241957364291341303854765613 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G006082P01AtanDown ^ 2)) * q11EdgeS002G006082P01AtanH3)) = q11EdgeS002G006082P01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G006082P01AtanDown ^ 2) 2 3 q11EdgeS002G006082P01AtanH3 q11EdgeS002G006082P01AtanH2 q11EdgeS002G006082P01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_fcc27e75b6fd1bbb : q11EdgeS002G006082P01AtanH1 = N3.frac (2458775085351800868212907160266539532493763017302229788723640773584166800082079471653405696856684763) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G006082P01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G006082P01AtanH1_exact : hsum (-q11EdgeS002G006082P01AtanDown ^ 2) 1 5 = q11EdgeS002G006082P01AtanH1 := by
  have hBridge1 : q11EdgeS002G006082P01AtanDown = N3.frac (82447921253) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (82447921253 : Int) * (82447921253 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6797659718940889090009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G006082P01AtanDown * q11EdgeS002G006082P01AtanDown) = N3.frac (6797659718940889090009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G006082P01AtanDown ^ 2) = (q11EdgeS002G006082P01AtanDown * q11EdgeS002G006082P01AtanDown) := pow_two q11EdgeS002G006082P01AtanDown
  have hBridge8 : (q11EdgeS002G006082P01AtanDown ^ 2) = N3.frac (6797659718940889090009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G006082P01AtanDown ^ 2)) = N3.frac (-6797659718940889090009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6797659718940889090009) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G006082P01AtanH1 = N3.frac (2458775085351800868212907160266539532493763017302229788723640773584166800082079471653405696856684763) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_fcc27e75b6fd1bbb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G006082P01AtanH2 = N3.frac (1219528702466720871278414416964465785443516593919241957364291341303854765613) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_7406b7c3cc5288f1
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-6797659718940889090009 : Int) * (1219528702466720871278414416964465785443516593919241957364291341303854765613 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-8289941136850276953342910359293159872360706019704160565192283450496983194560363623115513555060517 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G006082P01AtanDown ^ 2)) * q11EdgeS002G006082P01AtanH2) = N3.frac (-8289941136850276953342910359293159872360706019704160565192283450496983194560363623115513555060517) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-8289941136850276953342910359293159872360706019704160565192283450496983194560363623115513555060517 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2458775085351800868212907160266539532493763017302229788723640773584166800082079471653405696856684763 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G006082P01AtanDown ^ 2)) * q11EdgeS002G006082P01AtanH2)) = N3.frac (2458775085351800868212907160266539532493763017302229788723640773584166800082079471653405696856684763) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2458775085351800868212907160266539532493763017302229788723640773584166800082079471653405696856684763 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2458775085351800868212907160266539532493763017302229788723640773584166800082079471653405696856684763 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G006082P01AtanDown ^ 2)) * q11EdgeS002G006082P01AtanH2)) = q11EdgeS002G006082P01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G006082P01AtanDown ^ 2) 1 4 q11EdgeS002G006082P01AtanH2 q11EdgeS002G006082P01AtanH1 q11EdgeS002G006082P01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_32369ef8520f3c11 : q11EdgeS002G006082P01AtanH0 = N3.frac (8930781911215506879884558168114896300277051582501686486520030733784409762451800813167688373172050788296173831413222418714973) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G006082P01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G006082P01AtanH0_exact : hsum (-q11EdgeS002G006082P01AtanDown ^ 2) 0 6 = q11EdgeS002G006082P01AtanH0 := by
  have hBridge1 : q11EdgeS002G006082P01AtanDown = N3.frac (82447921253) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (82447921253 : Int) * (82447921253 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6797659718940889090009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G006082P01AtanDown * q11EdgeS002G006082P01AtanDown) = N3.frac (6797659718940889090009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G006082P01AtanDown ^ 2) = (q11EdgeS002G006082P01AtanDown * q11EdgeS002G006082P01AtanDown) := pow_two q11EdgeS002G006082P01AtanDown
  have hBridge8 : (q11EdgeS002G006082P01AtanDown ^ 2) = N3.frac (6797659718940889090009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G006082P01AtanDown ^ 2)) = N3.frac (-6797659718940889090009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6797659718940889090009) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G006082P01AtanH0 = N3.frac (8930781911215506879884558168114896300277051582501686486520030733784409762451800813167688373172050788296173831413222418714973) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_32369ef8520f3c11
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G006082P01AtanH1 = N3.frac (2458775085351800868212907160266539532493763017302229788723640773584166800082079471653405696856684763) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_fcc27e75b6fd1bbb
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-6797659718940889090009 : Int) * (2458775085351800868212907160266539532493763017302229788723640773584166800082079471653405696856684763 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-16713916355631383273201762875539844275378989651572985438203936628934247836553926224032775943626797629230659472347645832867 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G006082P01AtanDown ^ 2)) * q11EdgeS002G006082P01AtanH1) = N3.frac (-16713916355631383273201762875539844275378989651572985438203936628934247836553926224032775943626797629230659472347645832867) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-16713916355631383273201762875539844275378989651572985438203936628934247836553926224032775943626797629230659472347645832867 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8930781911215506879884558168114896300277051582501686486520030733784409762451800813167688373172050788296173831413222418714973 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G006082P01AtanDown ^ 2)) * q11EdgeS002G006082P01AtanH1)) = N3.frac (8930781911215506879884558168114896300277051582501686486520030733784409762451800813167688373172050788296173831413222418714973) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8930781911215506879884558168114896300277051582501686486520030733784409762451800813167688373172050788296173831413222418714973 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8930781911215506879884558168114896300277051582501686486520030733784409762451800813167688373172050788296173831413222418714973 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G006082P01AtanDown ^ 2)) * q11EdgeS002G006082P01AtanH1)) = q11EdgeS002G006082P01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G006082P01AtanDown ^ 2) 0 5 q11EdgeS002G006082P01AtanH1 q11EdgeS002G006082P01AtanH0 q11EdgeS002G006082P01AtanH1_exact hBridge33
theorem q11EdgeS002G006082P01AtanP0_exact : (q11EdgeS002G006082P01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G006082P01AtanP0 := by
  have hBridge1 : q11EdgeS002G006082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G006082P01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_4a48c4e2dc340c37 : q11EdgeS002G006082P01AtanP1 = N3.frac (6797659718940889090009) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G006082P01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G006082P01AtanP1_exact : (q11EdgeS002G006082P01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G006082P01AtanP1 := by
  have hBridge1 : q11EdgeS002G006082P01AtanP1 = N3.frac (6797659718940889090009) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_4a48c4e2dc340c37
  have hBridge2 : q11EdgeS002G006082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G006082P01AtanDown = N3.frac (82447921253) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (82447921253 : Int) * (82447921253 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6797659718940889090009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G006082P01AtanDown * q11EdgeS002G006082P01AtanDown) = N3.frac (6797659718940889090009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G006082P01AtanDown ^ 2) = (q11EdgeS002G006082P01AtanDown * q11EdgeS002G006082P01AtanDown) := pow_two q11EdgeS002G006082P01AtanDown
  have hBridge10 : (q11EdgeS002G006082P01AtanDown ^ 2) = N3.frac (6797659718940889090009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (6797659718940889090009 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6797659718940889090009 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G006082P01AtanP0 * (q11EdgeS002G006082P01AtanDown ^ 2)) = N3.frac (6797659718940889090009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6797659718940889090009 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (6797659718940889090009 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G006082P01AtanP0 * (q11EdgeS002G006082P01AtanDown ^ 2)) = q11EdgeS002G006082P01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G006082P01AtanDown ^ 2) 0 q11EdgeS002G006082P01AtanP0 q11EdgeS002G006082P01AtanP1 q11EdgeS002G006082P01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_80604ec51f53a46c : q11EdgeS002G006082P01AtanP2 = N3.frac (46208177654511527257404983394621964103620081) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G006082P01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G006082P01AtanP2_exact : (q11EdgeS002G006082P01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G006082P01AtanP2 := by
  have hBridge1 : q11EdgeS002G006082P01AtanP2 = N3.frac (46208177654511527257404983394621964103620081) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_80604ec51f53a46c
  have hBridge2 : q11EdgeS002G006082P01AtanP1 = N3.frac (6797659718940889090009) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_4a48c4e2dc340c37
  have hBridge3 : q11EdgeS002G006082P01AtanDown = N3.frac (82447921253) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (82447921253 : Int) * (82447921253 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6797659718940889090009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G006082P01AtanDown * q11EdgeS002G006082P01AtanDown) = N3.frac (6797659718940889090009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G006082P01AtanDown ^ 2) = (q11EdgeS002G006082P01AtanDown * q11EdgeS002G006082P01AtanDown) := pow_two q11EdgeS002G006082P01AtanDown
  have hBridge10 : (q11EdgeS002G006082P01AtanDown ^ 2) = N3.frac (6797659718940889090009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6797659718940889090009 : Int) * (6797659718940889090009 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (46208177654511527257404983394621964103620081 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G006082P01AtanP1 * (q11EdgeS002G006082P01AtanDown ^ 2)) = N3.frac (46208177654511527257404983394621964103620081) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (46208177654511527257404983394621964103620081 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (46208177654511527257404983394621964103620081 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G006082P01AtanP1 * (q11EdgeS002G006082P01AtanDown ^ 2)) = q11EdgeS002G006082P01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G006082P01AtanDown ^ 2) 1 q11EdgeS002G006082P01AtanP1 q11EdgeS002G006082P01AtanP2 q11EdgeS002G006082P01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_ff76ea030ef75488 : q11EdgeS002G006082P01AtanP3 = N3.frac (314107467927737500028648431708701197558167818139616519394748870729) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G006082P01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G006082P01AtanP3_exact : (q11EdgeS002G006082P01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G006082P01AtanP3 := by
  have hBridge1 : q11EdgeS002G006082P01AtanP3 = N3.frac (314107467927737500028648431708701197558167818139616519394748870729) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_ff76ea030ef75488
  have hBridge2 : q11EdgeS002G006082P01AtanP2 = N3.frac (46208177654511527257404983394621964103620081) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_80604ec51f53a46c
  have hBridge3 : q11EdgeS002G006082P01AtanDown = N3.frac (82447921253) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (82447921253 : Int) * (82447921253 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6797659718940889090009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G006082P01AtanDown * q11EdgeS002G006082P01AtanDown) = N3.frac (6797659718940889090009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G006082P01AtanDown ^ 2) = (q11EdgeS002G006082P01AtanDown * q11EdgeS002G006082P01AtanDown) := pow_two q11EdgeS002G006082P01AtanDown
  have hBridge10 : (q11EdgeS002G006082P01AtanDown ^ 2) = N3.frac (6797659718940889090009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (46208177654511527257404983394621964103620081 : Int) * (6797659718940889090009 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (314107467927737500028648431708701197558167818139616519394748870729 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G006082P01AtanP2 * (q11EdgeS002G006082P01AtanDown ^ 2)) = N3.frac (314107467927737500028648431708701197558167818139616519394748870729) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (314107467927737500028648431708701197558167818139616519394748870729 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (314107467927737500028648431708701197558167818139616519394748870729 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G006082P01AtanP2 * (q11EdgeS002G006082P01AtanDown ^ 2)) = q11EdgeS002G006082P01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G006082P01AtanDown ^ 2) 2 q11EdgeS002G006082P01AtanP2 q11EdgeS002G006082P01AtanP3 q11EdgeS002G006082P01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_343d8a63d72b5489 : q11EdgeS002G006082P01AtanP4 = N3.frac (2135195682150898428486327379582291675080102189989413965111742929526061758855289186446561) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G006082P01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G006082P01AtanP4_exact : (q11EdgeS002G006082P01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G006082P01AtanP4 := by
  have hBridge1 : q11EdgeS002G006082P01AtanP4 = N3.frac (2135195682150898428486327379582291675080102189989413965111742929526061758855289186446561) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_343d8a63d72b5489
  have hBridge2 : q11EdgeS002G006082P01AtanP3 = N3.frac (314107467927737500028648431708701197558167818139616519394748870729) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_ff76ea030ef75488
  have hBridge3 : q11EdgeS002G006082P01AtanDown = N3.frac (82447921253) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (82447921253 : Int) * (82447921253 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6797659718940889090009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G006082P01AtanDown * q11EdgeS002G006082P01AtanDown) = N3.frac (6797659718940889090009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G006082P01AtanDown ^ 2) = (q11EdgeS002G006082P01AtanDown * q11EdgeS002G006082P01AtanDown) := pow_two q11EdgeS002G006082P01AtanDown
  have hBridge10 : (q11EdgeS002G006082P01AtanDown ^ 2) = N3.frac (6797659718940889090009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (314107467927737500028648431708701197558167818139616519394748870729 : Int) * (6797659718940889090009 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (2135195682150898428486327379582291675080102189989413965111742929526061758855289186446561 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G006082P01AtanP3 * (q11EdgeS002G006082P01AtanDown ^ 2)) = N3.frac (2135195682150898428486327379582291675080102189989413965111742929526061758855289186446561) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2135195682150898428486327379582291675080102189989413965111742929526061758855289186446561 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (2135195682150898428486327379582291675080102189989413965111742929526061758855289186446561 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G006082P01AtanP3 * (q11EdgeS002G006082P01AtanDown ^ 2)) = q11EdgeS002G006082P01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G006082P01AtanDown ^ 2) 3 q11EdgeS002G006082P01AtanP3 q11EdgeS002G006082P01AtanP4 q11EdgeS002G006082P01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_07f86dfd9fedcaf0 : q11EdgeS002G006082P01AtanP5 = N3.frac (14514333680613676167201116168147328517292399020911555808788620015787807128312545159887666309482040715597509049) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G006082P01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G006082P01AtanP5_exact : (q11EdgeS002G006082P01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G006082P01AtanP5 := by
  have hBridge1 : q11EdgeS002G006082P01AtanP5 = N3.frac (14514333680613676167201116168147328517292399020911555808788620015787807128312545159887666309482040715597509049) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_07f86dfd9fedcaf0
  have hBridge2 : q11EdgeS002G006082P01AtanP4 = N3.frac (2135195682150898428486327379582291675080102189989413965111742929526061758855289186446561) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_343d8a63d72b5489
  have hBridge3 : q11EdgeS002G006082P01AtanDown = N3.frac (82447921253) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (82447921253 : Int) * (82447921253 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6797659718940889090009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G006082P01AtanDown * q11EdgeS002G006082P01AtanDown) = N3.frac (6797659718940889090009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G006082P01AtanDown ^ 2) = (q11EdgeS002G006082P01AtanDown * q11EdgeS002G006082P01AtanDown) := pow_two q11EdgeS002G006082P01AtanDown
  have hBridge10 : (q11EdgeS002G006082P01AtanDown ^ 2) = N3.frac (6797659718940889090009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2135195682150898428486327379582291675080102189989413965111742929526061758855289186446561 : Int) * (6797659718940889090009 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (14514333680613676167201116168147328517292399020911555808788620015787807128312545159887666309482040715597509049 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G006082P01AtanP4 * (q11EdgeS002G006082P01AtanDown ^ 2)) = N3.frac (14514333680613676167201116168147328517292399020911555808788620015787807128312545159887666309482040715597509049) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (14514333680613676167201116168147328517292399020911555808788620015787807128312545159887666309482040715597509049 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (14514333680613676167201116168147328517292399020911555808788620015787807128312545159887666309482040715597509049 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G006082P01AtanP4 * (q11EdgeS002G006082P01AtanDown ^ 2)) = q11EdgeS002G006082P01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G006082P01AtanDown ^ 2) 4 q11EdgeS002G006082P01AtanP4 q11EdgeS002G006082P01AtanP5 q11EdgeS002G006082P01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_17f6f788557f1a89 : q11EdgeS002G006082P01AtanP6 = N3.frac (98663501407974642210519241594491678875248444212112743097469308964732843242972918609619852792217213379444286220554615643820752991441) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS002G006082P01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G006082P01AtanP6_exact : (q11EdgeS002G006082P01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G006082P01AtanP6 := by
  have hBridge1 : q11EdgeS002G006082P01AtanP6 = N3.frac (98663501407974642210519241594491678875248444212112743097469308964732843242972918609619852792217213379444286220554615643820752991441) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_17f6f788557f1a89
  have hBridge2 : q11EdgeS002G006082P01AtanP5 = N3.frac (14514333680613676167201116168147328517292399020911555808788620015787807128312545159887666309482040715597509049) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_07f86dfd9fedcaf0
  have hBridge3 : q11EdgeS002G006082P01AtanDown = N3.frac (82447921253) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (82447921253 : Int) * (82447921253 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6797659718940889090009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G006082P01AtanDown * q11EdgeS002G006082P01AtanDown) = N3.frac (6797659718940889090009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G006082P01AtanDown ^ 2) = (q11EdgeS002G006082P01AtanDown * q11EdgeS002G006082P01AtanDown) := pow_two q11EdgeS002G006082P01AtanDown
  have hBridge10 : (q11EdgeS002G006082P01AtanDown ^ 2) = N3.frac (6797659718940889090009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (14514333680613676167201116168147328517292399020911555808788620015787807128312545159887666309482040715597509049 : Int) * (6797659718940889090009 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (98663501407974642210519241594491678875248444212112743097469308964732843242972918609619852792217213379444286220554615643820752991441 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G006082P01AtanP5 * (q11EdgeS002G006082P01AtanDown ^ 2)) = N3.frac (98663501407974642210519241594491678875248444212112743097469308964732843242972918609619852792217213379444286220554615643820752991441) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (98663501407974642210519241594491678875248444212112743097469308964732843242972918609619852792217213379444286220554615643820752991441 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (98663501407974642210519241594491678875248444212112743097469308964732843242972918609619852792217213379444286220554615643820752991441 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G006082P01AtanP5 * (q11EdgeS002G006082P01AtanDown ^ 2)) = q11EdgeS002G006082P01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G006082P01AtanDown ^ 2) 5 q11EdgeS002G006082P01AtanP5 q11EdgeS002G006082P01AtanP6 q11EdgeS002G006082P01AtanP5_exact hBridge19
def q11EdgeS002G006082P01AtanSeries : QI := ⟨((11572100582873977152315716162491100297125245115592173771641196439336249682693371050333047004287818757295075339288820014568563383738335221678594252726912943856227 : Rat) / (45045 * 2 ^ 520)), ((11572100583014652688546820818092819796961413313684061773791600797299746997664097443047651531056808168692558292896185676758125291710648946531364883996369184155037 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS002G006082P01AtanShifted : QI := ⟨((11572100582873977152315716162491100297125245115592173771641196439336249682693371050333047004287818757295075339288820014568563383738335221678594252726912943856227 : Rat) / (45045 * 2 ^ 520)), ((11572100583014652688546820818092819796961413313684061773791600797299746997664097443047651531056808168692558292896185676758125291710648946531364883996369184155037 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS002G006082P01AtanPositive : QI := ⟨((4411554293434282066343050664925252165351313707529655007359424431084268857059472651630584037229476215859077035943585632066438289767997579006283332139322514582575825346575686807 : Rat) / (859165191650390625 * 2 ^ 520)), ((4411554293436965239274801280657505769980154487822708470262068753302227026908604434334215180961725627510061508240135499949394655140443388618146964935477954547826860898809062249 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS002G006082P01AtanValue : QI := ⟨((1644814917587 : Rat) / 1099511627776), ((1644814917589 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_a17538f0ce2cb903 : q11EdgeS002G006082P01AtanSeries.lo = N3.frac (11572100582873977152315716162491100297125245115592173771641196439336249682693371050333047004287818757295075339288820014568563383738335221678594252726912943856227) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G006082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0df09af62676be29 : q11EdgeS002G006082P01AtanSeries.hi = N3.frac (11572100583014652688546820818092819796961413313684061773791600797299746997664097443047651531056808168692558292896185676758125291710648946531364883996369184155037) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G006082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G006082P01AtanSeries_exact : atser q11EdgeS002G006082P01AtanRatio = q11EdgeS002G006082P01AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G006082P01AtanRatio q11EdgeS002G006082P01AtanDown q11EdgeS002G006082P01AtanUp q11EdgeS002G006082P01AtanH0 q11EdgeS002G006082P01AtanP6 q11EdgeS002G006082P01AtanSeries
    q11EdgeS002G006082P01AtanDown_exact q11EdgeS002G006082P01AtanUp_exact q11EdgeS002G006082P01AtanH0_exact q11EdgeS002G006082P01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G006082P01AtanDown = N3.frac (82447921253) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G006082P01AtanUp = N3.frac (41223960627) (549755813888) := rfl
  have hBridge6 : q11EdgeS002G006082P01AtanH0 = N3.frac (8930781911215506879884558168114896300277051582501686486520030733784409762451800813167688373172050788296173831413222418714973) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_32369ef8520f3c11
  have hBridge7 : q11EdgeS002G006082P01AtanP6 = N3.frac (98663501407974642210519241594491678875248444212112743097469308964732843242972918609619852792217213379444286220554615643820752991441) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_17f6f788557f1a89
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (82447921253 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 82447921253 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G006082P01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (82447921253 : Int) * (8930781911215506879884558168114896300277051582501686486520030733784409762451800813167688373172050788296173831413222418714973 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (736324403743612948745201781575434905621503390957118080180297739946196822773710509652090936475332921213959514093556659681186287356021169 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G006082P01AtanDown * q11EdgeS002G006082P01AtanH0) = N3.frac (736324403743612948745201781575434905621503390957118080180297739946196822773710509652090936475332921213959514093556659681186287356021169) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (82447921253 : Int) * (98663501407974642210519241594491678875248444212112743097469308964732843242972918609619852792217213379444286220554615643820752991441 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (8134600594629947927193740279223932098470247339211035071657968889108620413879424339137515871278176979979520519213079940587415338685491750995573 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G006082P01AtanDown * q11EdgeS002G006082P01AtanP6) = N3.frac (8134600594629947927193740279223932098470247339211035071657968889108620413879424339137515871278176979979520519213079940587415338685491750995573) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (8134600594629947927193740279223932098470247339211035071657968889108620413879424339137515871278176979979520519213079940587415338685491750995573 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (8134600594629947927193740279223932098470247339211035071657968889108620413879424339137515871278176979979520519213079940587415338685491750995573 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G006082P01AtanDown * q11EdgeS002G006082P01AtanP6) / (13 : Rat)) = N3.frac (8134600594629947927193740279223932098470247339211035071657968889108620413879424339137515871278176979979520519213079940587415338685491750995573) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((736324403743612948745201781575434905621503390957118080180297739946196822773710509652090936475332921213959514093556659681186287356021169 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (8134600594629947927193740279223932098470247339211035071657968889108620413879424339137515871278176979979520519213079940587415338685491750995573 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (11572100582873977152315716162491100297125245115592173771641196439336249682693371050333047004287818757295075339288820014568563383738335221678594252726912943856227 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G006082P01AtanDown * q11EdgeS002G006082P01AtanH0) - ((q11EdgeS002G006082P01AtanDown * q11EdgeS002G006082P01AtanP6) / (13 : Rat))) = N3.frac (11572100582873977152315716162491100297125245115592173771641196439336249682693371050333047004287818757295075339288820014568563383738335221678594252726912943856227) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((736324403743612948745201781575434905621503390957118080180297739946196822773710509652090936475332921213959514093556659681186287356021169 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (8134600594629947927193740279223932098470247339211035071657968889108620413879424339137515871278176979979520519213079940587415338685491750995573 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (11572100582874033525097836948030235749745380137441616170455257171809296272417772573072515188698488980280063297055291272645761530382323492466891343184747343177117 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G006082P01AtanDown * q11EdgeS002G006082P01AtanH0) + ((q11EdgeS002G006082P01AtanDown * q11EdgeS002G006082P01AtanP6) / (13 : Rat))) = N3.frac (11572100582874033525097836948030235749745380137441616170455257171809296272417772573072515188698488980280063297055291272645761530382323492466891343184747343177117) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((41223960627 : Int) * 1099511627776 - (82447921253 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS002G006082P01AtanUp - q11EdgeS002G006082P01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((11572100582874033525097836948030235749745380137441616170455257171809296272417772573072515188698488980280063297055291272645761530382323492466891343184747343177117 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (11572100583014652688546820818092819796961413313684061773791600797299746997664097443047651531056808168692558292896185676758125291710648946531364883996369184155037 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G006082P01AtanDown * q11EdgeS002G006082P01AtanH0) + ((q11EdgeS002G006082P01AtanDown * q11EdgeS002G006082P01AtanP6) / (13 : Rat))) + (q11EdgeS002G006082P01AtanUp - q11EdgeS002G006082P01AtanDown)) = N3.frac (11572100583014652688546820818092819796961413313684061773791600797299746997664097443047651531056808168692558292896185676758125291710648946531364883996369184155037) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G006082P01AtanSeries.lo = N3.frac (11572100582873977152315716162491100297125245115592173771641196439336249682693371050333047004287818757295075339288820014568563383738335221678594252726912943856227) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a17538f0ce2cb903
  have hBridge52 : q11EdgeS002G006082P01AtanSeries.hi = N3.frac (11572100583014652688546820818092819796961413313684061773791600797299746997664097443047651531056808168692558292896185676758125291710648946531364883996369184155037) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0df09af62676be29
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (11572100582873977152315716162491100297125245115592173771641196439336249682693371050333047004287818757295075339288820014568563383738335221678594252726912943856227 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (11572100582873977152315716162491100297125245115592173771641196439336249682693371050333047004287818757295075339288820014568563383738335221678594252726912943856227 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G006082P01AtanDown * q11EdgeS002G006082P01AtanH0) - ((q11EdgeS002G006082P01AtanDown * q11EdgeS002G006082P01AtanP6) / (13 : Rat))) = q11EdgeS002G006082P01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (11572100583014652688546820818092819796961413313684061773791600797299746997664097443047651531056808168692558292896185676758125291710648946531364883996369184155037 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (11572100583014652688546820818092819796961413313684061773791600797299746997664097443047651531056808168692558292896185676758125291710648946531364883996369184155037 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G006082P01AtanDown * q11EdgeS002G006082P01AtanH0) + ((q11EdgeS002G006082P01AtanDown * q11EdgeS002G006082P01AtanP6) / (13 : Rat))) + (q11EdgeS002G006082P01AtanUp - q11EdgeS002G006082P01AtanDown)) = q11EdgeS002G006082P01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_8894040dfa5f0285 : q11EdgeS002G006082P01AtanShifted.lo = N3.frac (11572100582873977152315716162491100297125245115592173771641196439336249682693371050333047004287818757295075339288820014568563383738335221678594252726912943856227) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G006082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6f5775042b89437b : q11EdgeS002G006082P01AtanShifted.hi = N3.frac (11572100583014652688546820818092819796961413313684061773791600797299746997664097443047651531056808168692558292896185676758125291710648946531364883996369184155037) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G006082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G006082P01AtanShifted_exact : atanS q11EdgeS002G006082P01AtanReduced = q11EdgeS002G006082P01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G006082P01AtanReduced q11EdgeS002G006082P01AtanRatio q11EdgeS002G006082P01AtanIndex q11EdgeS002G006082P01AtanSeries q11EdgeS002G006082P01AtanShifted
    q11EdgeS002G006082P01AtanIndex_exact q11EdgeS002G006082P01AtanRatio_exact q11EdgeS002G006082P01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G006082P01AtanSeries.lo = N3.frac (11572100582873977152315716162491100297125245115592173771641196439336249682693371050333047004287818757295075339288820014568563383738335221678594252726912943856227) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a17538f0ce2cb903
  have hBridge5 : q11EdgeS002G006082P01AtanSeries.hi = N3.frac (11572100583014652688546820818092819796961413313684061773791600797299746997664097443047651531056808168692558292896185676758125291710648946531364883996369184155037) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0df09af62676be29
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (11572100582873977152315716162491100297125245115592173771641196439336249682693371050333047004287818757295075339288820014568563383738335221678594252726912943856227 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (11572100582873977152315716162491100297125245115592173771641196439336249682693371050333047004287818757295075339288820014568563383738335221678594252726912943856227 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G006082P01AtanSeries.lo) = N3.frac (11572100582873977152315716162491100297125245115592173771641196439336249682693371050333047004287818757295075339288820014568563383738335221678594252726912943856227) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (11572100583014652688546820818092819796961413313684061773791600797299746997664097443047651531056808168692558292896185676758125291710648946531364883996369184155037 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (11572100583014652688546820818092819796961413313684061773791600797299746997664097443047651531056808168692558292896185676758125291710648946531364883996369184155037 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G006082P01AtanSeries.hi) = N3.frac (11572100583014652688546820818092819796961413313684061773791600797299746997664097443047651531056808168692558292896185676758125291710648946531364883996369184155037) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G006082P01AtanShifted.lo = N3.frac (11572100582873977152315716162491100297125245115592173771641196439336249682693371050333047004287818757295075339288820014568563383738335221678594252726912943856227) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8894040dfa5f0285
  have hBridge17 : q11EdgeS002G006082P01AtanShifted.hi = N3.frac (11572100583014652688546820818092819796961413313684061773791600797299746997664097443047651531056808168692558292896185676758125291710648946531364883996369184155037) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6f5775042b89437b
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (11572100582873977152315716162491100297125245115592173771641196439336249682693371050333047004287818757295075339288820014568563383738335221678594252726912943856227 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (11572100582873977152315716162491100297125245115592173771641196439336249682693371050333047004287818757295075339288820014568563383738335221678594252726912943856227 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G006082P01AtanSeries.lo) = q11EdgeS002G006082P01AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (11572100583014652688546820818092819796961413313684061773791600797299746997664097443047651531056808168692558292896185676758125291710648946531364883996369184155037 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (11572100583014652688546820818092819796961413313684061773791600797299746997664097443047651531056808168692558292896185676758125291710648946531364883996369184155037 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G006082P01AtanSeries.hi) = q11EdgeS002G006082P01AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G006082P01AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_84a2cc80fb97bca6 : q11EdgeS002G006082P01AtanPositive.lo = N3.frac (4411554293434282066343050664925252165351313707529655007359424431084268857059472651630584037229476215859077035943585632066438289767997579006283332139322514582575825346575686807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G006082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9c6113a6ce8ae4b4 : q11EdgeS002G006082P01AtanPositive.hi = N3.frac (4411554293436965239274801280657505769980154487822708470262068753302227026908604434334215180961725627510061508240135499949394655140443388618146964935477954547826860898809062249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G006082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G006082P01AtanPositive_exact : atanP q11EdgeS002G006082P01AtanMagnitude = q11EdgeS002G006082P01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G006082P01AtanMagnitude q11EdgeS002G006082P01AtanReduced q11EdgeS002G006082P01AtanShifted q11EdgeS002G006082P01AtanPositive
    q11EdgeS002G006082P01AtanReduced_exact q11EdgeS002G006082P01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G006082P01AtanMagnitude = N3.frac (1268175919515066641047) (95095372987500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (95095372987500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 95095372987499999999 rfl
  have hInt7 : (1 : Int) * 95095372987500000000 < (1268175919515066641047 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1173080546527566641046 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G006082P01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G006082P01AtanShifted.lo = N3.frac (11572100582873977152315716162491100297125245115592173771641196439336249682693371050333047004287818757295075339288820014568563383738335221678594252726912943856227) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8894040dfa5f0285
  have hBridge24 : q11EdgeS002G006082P01AtanShifted.hi = N3.frac (11572100583014652688546820818092819796961413313684061773791600797299746997664097443047651531056808168692558292896185676758125291710648946531364883996369184155037) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6f5775042b89437b
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (11572100583014652688546820818092819796961413313684061773791600797299746997664097443047651531056808168692558292896185676758125291710648946531364883996369184155037 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4411554293434282066343050664925252165351313707529655007359424431084268857059472651630584037229476215859077035943585632066438289767997579006283332139322514582575825346575686807 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G006082P01AtanShifted.hi) = N3.frac (4411554293434282066343050664925252165351313707529655007359424431084268857059472651630584037229476215859077035943585632066438289767997579006283332139322514582575825346575686807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (11572100582873977152315716162491100297125245115592173771641196439336249682693371050333047004287818757295075339288820014568563383738335221678594252726912943856227 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4411554293436965239274801280657505769980154487822708470262068753302227026908604434334215180961725627510061508240135499949394655140443388618146964935477954547826860898809062249 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G006082P01AtanShifted.lo) = N3.frac (4411554293436965239274801280657505769980154487822708470262068753302227026908604434334215180961725627510061508240135499949394655140443388618146964935477954547826860898809062249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G006082P01AtanPositive.lo = N3.frac (4411554293434282066343050664925252165351313707529655007359424431084268857059472651630584037229476215859077035943585632066438289767997579006283332139322514582575825346575686807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_84a2cc80fb97bca6
  have hBridge46 : q11EdgeS002G006082P01AtanPositive.hi = N3.frac (4411554293436965239274801280657505769980154487822708470262068753302227026908604434334215180961725627510061508240135499949394655140443388618146964935477954547826860898809062249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9c6113a6ce8ae4b4
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4411554293434282066343050664925252165351313707529655007359424431084268857059472651630584037229476215859077035943585632066438289767997579006283332139322514582575825346575686807 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4411554293434282066343050664925252165351313707529655007359424431084268857059472651630584037229476215859077035943585632066438289767997579006283332139322514582575825346575686807 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G006082P01AtanShifted.hi) = q11EdgeS002G006082P01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4411554293436965239274801280657505769980154487822708470262068753302227026908604434334215180961725627510061508240135499949394655140443388618146964935477954547826860898809062249 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4411554293436965239274801280657505769980154487822708470262068753302227026908604434334215180961725627510061508240135499949394655140443388618146964935477954547826860898809062249 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G006082P01AtanShifted.lo) = q11EdgeS002G006082P01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G006082P01AtanValue_exact : atanI q11EdgeS002G006082P01AtanArgument = q11EdgeS002G006082P01AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G006082P01AtanArgument q11EdgeS002G006082P01AtanMagnitude q11EdgeS002G006082P01AtanPositive q11EdgeS002G006082P01AtanValue
    q11EdgeS002G006082P01AtanMagnitude_exact q11EdgeS002G006082P01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G006082P01AtanArgument = N3.frac (1268175919515066641047) (95095372987500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (95095372987500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 95095372987499999999 rfl
  have hInt7 : (0 : Int) * 95095372987500000000 ≤ (1268175919515066641047 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1268175919515066641047 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G006082P01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G006082P01AtanPositive.lo = N3.frac (4411554293434282066343050664925252165351313707529655007359424431084268857059472651630584037229476215859077035943585632066438289767997579006283332139322514582575825346575686807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_84a2cc80fb97bca6
  have hBridge10 : q11EdgeS002G006082P01AtanPositive.hi = N3.frac (4411554293436965239274801280657505769980154487822708470262068753302227026908604434334215180961725627510061508240135499949394655140443388618146964935477954547826860898809062249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9c6113a6ce8ae4b4
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1644814917587 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4411554293434282066343050664925252165351313707529655007359424431084268857059472651630584037229476215859077035943585632066438289767997579006283332139322514582575825346575686807 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2390767624625345996155207769022943227171178479244584123895775655987638438402116992275960161983341005519997568966415998087127485010791191741107344358221952960112748749737951232 rfl
  have hInt13 : (4411554293434282066343050664925252165351313707529655007359424431084268857059472651630584037229476215859077035943585632066438289767997579006283332139322514582575825346575686807 : Int) * 1099511627776 < ((1644814917587 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 558229974028288214539674828849040849060794340035612944949721537530168498778854314218377864193066049657236244764102869885076341411396958860636326147046885439887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS002G006082P01AtanPositive.lo) = N3.frac (1644814917587) 1099511627776 := root129_rdn_cert (1644814917587 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1644814917589 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4411554293436965239274801280657505769980154487822708470262068753302227026908604434334215180961725627510061508240135499949394655140443388618146964935477954547826860898809062249 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2391949863765333442520760181451213806884400961444475591681708452366602242027346716715792646199170678022685979982993467953416283278972697776969864763564091065878453218101428223 rfl
  have hInt17 : (4411554293436965239274801280657505769980154487822708470262068753302227026908604434334215180961725627510061508240135499949394655140443388618146964935477954547826860898809062249 : Int) * 1099511627776 ≤ (1644814917589 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 557047734888300768174122416420770269347571857835721477163788741151204695153624589778545379977236377154547833747525400018787543143215452824773805741704747334121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS002G006082P01AtanPositive.hi) = N3.frac (1644814917589) 1099511627776 := root129_rup_cert (1644814917589 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G006082P01AtanValue.lo = N3.frac (1644814917587) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G006082P01AtanValue.hi = N3.frac (1644814917589) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1644814917587 : Int) * 1099511627776 = (1644814917587 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G006082P01AtanPositive.lo) = q11EdgeS002G006082P01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1644814917589 : Int) * 1099511627776 = (1644814917589 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G006082P01AtanPositive.hi) = q11EdgeS002G006082P01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G006082P01 : EV := ⟨⟨((-403907969741 : Rat) / 1099511627776), ((-201953984869 : Rat) / 549755813888)⟩, ⟨((1552470697287 : Rat) / 2199023255552), ((1552470697289 : Rat) / 2199023255552)⟩, ⟨((1644814917587 : Rat) / 1099511627776), ((1644814917589 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS002G006082P01AtU_exact : edge q11EdgeS002G006082P01U q11EdgeS002G006082Y = q11EdgeS002G006082P01 := by
  refine q11Edge082_exact q11EdgeS002G006082P01U q11EdgeS002G006082Y q11EdgeS002G006082P01LogArgument q11EdgeS002G006082P01AtanArgument q11EdgeS002G006082P01LogValue q11EdgeS002G006082P01AtanValue q11EdgeS002G006082P01
    q11EdgeS002G006082P01LogArgument_exact q11EdgeS002G006082P01AtanArgument_exact q11EdgeS002G006082P01LogValue_exact q11EdgeS002G006082P01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G006082P01U = N3.frac (1268175919515066641047) (627759102218075702500) := rfl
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
  have hInt18 : (0 : Int) * 627759102218075702500 ≤ (1268175919515066641047 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1268175919515066641047 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G006082P01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (251103640887230281 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 251103640887230280 rfl
  have hInt22 : (0 : Int) * 251103640887230281 ≤ (38038149195000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 38038149195000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G006082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G006082P01LogValue.lo = N3.frac (1552470697287) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G006082P01LogValue.hi = N3.frac (1552470697289) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1552470697287 : Int) * (2199023255552 : Int) = (1552470697287 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G006082P01LogValue.lo) = N3.frac (1552470697287) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1552470697289 : Int) * (2199023255552 : Int) = (1552470697289 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G006082P01LogValue.hi) = N3.frac (1552470697289) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G006082P01AtanValue.lo = N3.frac (1644814917587) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G006082P01AtanValue.hi = N3.frac (1644814917589) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1552470697287 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-646552558265 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G006082P01LogValue.lo) - (1 : Rat)) = N3.frac (-646552558265) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (627759102218075702500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (276091372932398715114467885056000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1268175919515066641047 : Int) * (-646552558265 : Int) * (276091372932398715114467885056000 : Int) = (-163988477018507014996179661620691 : Int) * 627759102218075702500 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G006082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G006082P01LogValue.lo) - (1 : Rat))) = N3.frac (-163988477018507014996179661620691) (276091372932398715114467885056000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (251103640887230281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4313927702068729923663560704 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (38038149195000000 : Int) * (1644814917587 : Int) * (4313927702068729923663560704 : Int) = (977589300520873990507265625 : Int) * 251103640887230281 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G006082Y * q11EdgeS002G006082P01AtanValue.lo) = N3.frac (977589300520873990507265625) (4313927702068729923663560704) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (276091372932398715114467885056000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4313927702068729923663560704 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (276091372932398715114467885056000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-163988477018507014996179661620691 : Int) * 4313927702068729923663560704 + (977589300520873990507265625 : Int) * 276091372932398715114467885056000) * (276091372932398715114467885056000 : Int) = (-101422761785171079603714661620691 : Int) * 276091372932398715114467885056000 * 4313927702068729923663560704 := rfl
  have hBridge57 : ((q11EdgeS002G006082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G006082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS002G006082Y * q11EdgeS002G006082P01AtanValue.lo)) = N3.frac (-101422761785171079603714661620691) (276091372932398715114467885056000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1552470697289 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-646552558263 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G006082P01LogValue.hi) - (1 : Rat)) = N3.frac (-646552558263) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (627759102218075702500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (1380456864661993575572339425280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (1268175919515066641047 : Int) * (-646552558263 : Int) * (1380456864661993575572339425280000 : Int) = (-819942385089998723141868174821361 : Int) * 627759102218075702500 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS002G006082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G006082P01LogValue.hi) - (1 : Rat))) = N3.frac (-819942385089998723141868174821361) (1380456864661993575572339425280000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (251103640887230281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4313927702068729923663560704 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (38038149195000000 : Int) * (1644814917589 : Int) * (4313927702068729923663560704 : Int) = (977589300522062682669609375 : Int) * 251103640887230281 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS002G006082Y * q11EdgeS002G006082P01AtanValue.hi) = N3.frac (977589300522062682669609375) (4313927702068729923663560704) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1380456864661993575572339425280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4313927702068729923663560704 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1380456864661993575572339425280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-819942385089998723141868174821361 : Int) * 4313927702068729923663560704 + (977589300522062682669609375 : Int) * 1380456864661993575572339425280000) * (1380456864661993575572339425280000 : Int) = (-507113808922938664687593174821361 : Int) * 1380456864661993575572339425280000 * 4313927702068729923663560704 := rfl
  have hBridge77 : ((q11EdgeS002G006082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G006082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS002G006082Y * q11EdgeS002G006082P01AtanValue.hi)) = N3.frac (-507113808922938664687593174821361) (1380456864661993575572339425280000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (276091372932398715114467885056000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-403907969741 : Int) * 276091372932398715114467885056000 ≤ (-101422761785171079603714661620691 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 179505309282193253712118398582784 rfl
  have hInt80 : (-101422761785171079603714661620691 : Int) * 1099511627776 < ((-403907969741 : Int)+1) * 276091372932398715114467885056000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 96586063650205461402349486473215 rfl
  have hBridge81 : (rdn ((q11EdgeS002G006082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G006082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS002G006082Y * q11EdgeS002G006082P01AtanValue.lo))) = N3.frac (-403907969741) 1099511627776 := root129_rdn_cert (-403907969741 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1380456864661993575572339425280000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-403907969738 : Int)-1) * 1380456864661993575572339425280000 < (-507113808922938664687593174821361 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1343595029621460031928520476196863 rfl
  have hInt84 : (-507113808922938664687593174821361 : Int) * 1099511627776 ≤ (-403907969738 : Int) * 1380456864661993575572339425280000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 36861835040533543643818949083136 rfl
  have hBridge85 : (rup ((q11EdgeS002G006082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G006082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS002G006082Y * q11EdgeS002G006082P01AtanValue.hi))) = N3.frac (-403907969738) 1099511627776 := root129_rup_cert (-403907969738 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G006082P01.g.lo = N3.frac (-403907969741) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-403907969741 : Int) * 1099511627776 = (-403907969741 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G006082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G006082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS002G006082Y * q11EdgeS002G006082P01AtanValue.lo))) = q11EdgeS002G006082P01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G006082P01.g.hi = N3.frac (-201953984869) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-403907969738 : Int) * 549755813888 = (-201953984869 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G006082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G006082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS002G006082Y * q11EdgeS002G006082P01AtanValue.hi))) = q11EdgeS002G006082P01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G006082P01.l.lo = N3.frac (1552470697287) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1552470697287 : Int) * 2199023255552 = (1552470697287 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G006082P01LogValue.lo) = q11EdgeS002G006082P01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G006082P01.l.hi = N3.frac (1552470697289) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1552470697289 : Int) * 2199023255552 = (1552470697289 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G006082P01LogValue.hi) = q11EdgeS002G006082P01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G006082P01.a.lo = N3.frac (1644814917587) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1644814917587 : Int) * 1099511627776 = (1644814917587 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G006082P01AtanValue.lo = q11EdgeS002G006082P01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G006082P01.a.hi = N3.frac (1644814917589) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1644814917589 : Int) * 1099511627776 = (1644814917589 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS002G006082P01AtanValue.hi = q11EdgeS002G006082P01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G006082P01_exact : edge (q11EdgeS002G006082X - pinnedEdge 1) q11EdgeS002G006082Y = q11EdgeS002G006082P01 := by
  rw [q11EdgeS002G006082P01U_exact]
  exact q11EdgeS002G006082P01AtU_exact

end Li2Lean.P0.Q11Data
end
