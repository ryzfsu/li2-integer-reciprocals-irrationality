/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G022.Coordinates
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
def q11EdgeS002G022082P03U : Rat := ((2220736277383227815991 : Rat) / 1257757640114515201250)
def q11EdgeS002G022082P03LogArgument : Rat := ((4982521914341578014394158619963231755312081 : Rat) / 1581954281266434338549763831317328001562500)
def q11EdgeS002G022082P03AtanArgument : Rat := ((740245425794409271997 : Rat) / 75168182287500000000)
theorem q11EdgeS002G022082P03U_exact : q11EdgeS002G022082X - pinnedEdge 3 = q11EdgeS002G022082P03U := by
  have hBridge1 : q11EdgeS002G022082X = N3.frac (12027339209819199267089) (5031030560458060805000) := rfl
  have hBridge2 : pinnedEdge 3 = N3.frac (20) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5031030560458060805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1257757640114515201250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12027339209819199267089 : Int) * 32 - (20 : Int) * 5031030560458060805000) * (1257757640114515201250 : Int) = (2220736277383227815991 : Int) * 5031030560458060805000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G022082X - pinnedEdge 3) = N3.frac (2220736277383227815991) (1257757640114515201250) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G022082P03U = N3.frac (2220736277383227815991) (1257757640114515201250) := rfl
  have hInt9 : (1257757640114515201250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1257757640114515201250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2220736277383227815991 : Int) * 1257757640114515201250 = (2220736277383227815991 : Int) * 1257757640114515201250 := rfl
  have hBridge12 : (q11EdgeS002G022082X - pinnedEdge 3) = q11EdgeS002G022082P03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G022082P03LogArgument_exact : q11EdgeS002G022082P03U ^ 2 + q11EdgeS002G022082Y ^ 2 = q11EdgeS002G022082P03LogArgument := by
  have hBridge1 : q11EdgeS002G022082P03U = N3.frac (2220736277383227815991) (1257757640114515201250) := rfl
  have hInt2 : (1257757640114515201250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1257757640114515201250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1581954281266434338549763831317328001562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2220736277383227815991 : Int) * (2220736277383227815991 : Int) * (1581954281266434338549763831317328001562500 : Int) = (4931669613685916555800252369963231755312081 : Int) * 1257757640114515201250 * 1257757640114515201250 := rfl
  have hBridge6 : (q11EdgeS002G022082P03U * q11EdgeS002G022082P03U) = N3.frac (4931669613685916555800252369963231755312081) (1581954281266434338549763831317328001562500) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G022082P03U ^ 2) = (q11EdgeS002G022082P03U * q11EdgeS002G022082P03U) := pow_two q11EdgeS002G022082P03U
  have hBridge8 : (q11EdgeS002G022082P03U ^ 2) = N3.frac (4931669613685916555800252369963231755312081) (1581954281266434338549763831317328001562500) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G022082Y = N3.frac (180403637490000000) (1006206112091612161) := rfl
  have hInt10 : (1006206112091612161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1006206112091612161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1012450740010517976671848852043089921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (180403637490000000 : Int) * (180403637490000000 : Int) * (1012450740010517976671848852043089921 : Int) = (32545472419623333500100000000000000 : Int) * 1006206112091612161 * 1006206112091612161 := rfl
  have hBridge14 : (q11EdgeS002G022082Y * q11EdgeS002G022082Y) = N3.frac (32545472419623333500100000000000000) (1012450740010517976671848852043089921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G022082Y ^ 2) = (q11EdgeS002G022082Y * q11EdgeS002G022082Y) := pow_two q11EdgeS002G022082Y
  have hBridge16 : (q11EdgeS002G022082Y ^ 2) = N3.frac (32545472419623333500100000000000000) (1012450740010517976671848852043089921) := hBridge15.trans hBridge14
  have hInt17 : (1581954281266434338549763831317328001562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1012450740010517976671848852043089921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1581954281266434338549763831317328001562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((4931669613685916555800252369963231755312081 : Int) * 1012450740010517976671848852043089921 + (32545472419623333500100000000000000 : Int) * 1581954281266434338549763831317328001562500) * (1581954281266434338549763831317328001562500 : Int) = (4982521914341578014394158619963231755312081 : Int) * 1581954281266434338549763831317328001562500 * 1012450740010517976671848852043089921 := rfl
  have hBridge21 : ((q11EdgeS002G022082P03U ^ 2) + (q11EdgeS002G022082Y ^ 2)) = N3.frac (4982521914341578014394158619963231755312081) (1581954281266434338549763831317328001562500) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G022082P03LogArgument = N3.frac (4982521914341578014394158619963231755312081) (1581954281266434338549763831317328001562500) := rfl
  have hInt23 : (1581954281266434338549763831317328001562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1581954281266434338549763831317328001562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4982521914341578014394158619963231755312081 : Int) * 1581954281266434338549763831317328001562500 = (4982521914341578014394158619963231755312081 : Int) * 1581954281266434338549763831317328001562500 := rfl
  have hBridge26 : ((q11EdgeS002G022082P03U ^ 2) + (q11EdgeS002G022082Y ^ 2)) = q11EdgeS002G022082P03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G022082P03AtanArgument_exact : q11EdgeS002G022082P03U / q11EdgeS002G022082Y = q11EdgeS002G022082P03AtanArgument := by
  have hBridge1 : q11EdgeS002G022082P03U = N3.frac (2220736277383227815991) (1257757640114515201250) := rfl
  have hBridge2 : q11EdgeS002G022082Y = N3.frac (180403637490000000) (1006206112091612161) := rfl
  have hInt3 : (1257757640114515201250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1006206112091612161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (75168182287500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (180403637490000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2220736277383227815991 : Int) * 1006206112091612161 * (75168182287500000000 : Int) = (740245425794409271997 : Int) * 1257757640114515201250 * (180403637490000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G022082P03U / q11EdgeS002G022082Y) = N3.frac (740245425794409271997) (75168182287500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G022082P03AtanArgument = N3.frac (740245425794409271997) (75168182287500000000) := rfl
  have hInt10 : (75168182287500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (75168182287500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (740245425794409271997 : Int) * 75168182287500000000 = (740245425794409271997 : Int) * 75168182287500000000 := rfl
  have hBridge13 : (q11EdgeS002G022082P03U / q11EdgeS002G022082Y) = q11EdgeS002G022082P03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G022082P03LogK : Int := 2
def q11EdgeS002G022082P03LogDown : Rat := ((865755231573 : Rat) / 1099511627776)
def q11EdgeS002G022082P03LogUp : Rat := ((432877615787 : Rat) / 549755813888)
def q11EdgeS002G022082P03LogY : Rat := ((-233756396203 : Rat) / 1965266859349)
theorem q11EdgeS002G022082P03LogK_exact : logRed q11EdgeS002G022082P03LogArgument = q11EdgeS002G022082P03LogK := by
  have hBridge1 : q11EdgeS002G022082P03LogArgument = N3.frac (4982521914341578014394158619963231755312081) (1581954281266434338549763831317328001562500) := rfl
  have hInt2 : (1581954281266434338549763831317328001562500 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (221211474684924914844412112375995706549821 : Int) * 4982521914341578014394158619963231755312081 + (-696727480290451886062007769971460115608083 : Int) * 1581954281266434338549763831317328001562500 = 1 := rfl
  have hBridge4 : q11EdgeS002G022082P03LogArgument.num = (4982521914341578014394158619963231755312081 : Int) ∧ q11EdgeS002G022082P03LogArgument.den = (1581954281266434338549763831317328001562500 : Nat) := N3.canonical hInt2 (221211474684924914844412112375995706549821) (-696727480290451886062007769971460115608083) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 141 ≤ 4982521914341578014394158619963231755312081 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (4982521914341578014394158619963231755312081 : Nat) < 2 ^ (141 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 4982521914341578014394158619963231755312081 = 141 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1581954281266434338549763831317328001562500 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1581954281266434338549763831317328001562500 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1581954281266434338549763831317328001562500 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (1581954281266434338549763831317328001562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3163908562532868677099527662634656003125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4982521914341578014394158619963231755312081 : Int) * 1 * (3163908562532868677099527662634656003125000 : Int) = (4982521914341578014394158619963231755312081 : Int) * 1581954281266434338549763831317328001562500 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS002G022082P03LogArgument / pow2z (1 : Int)) = N3.frac (4982521914341578014394158619963231755312081) (3163908562532868677099527662634656003125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (3163908562532868677099527662634656003125000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3163908562532868677099527662634656003124999 rfl
  have hInt41 : (4 : Int) * 3163908562532868677099527662634656003125000 < (4982521914341578014394158619963231755312081 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2291931492893259334784365209351071253436242 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS002G022082P03LogArgument / pow2z (1 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (141 : Int) - 140 = 1 := rfl
  have he : (Nat.log2 q11EdgeS002G022082P03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G022082P03LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 4982521914341578014394158619963231755312081 : Int) - (Nat.log2 1581954281266434338549763831317328001562500 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS002G022082P03LogArgument (1) he hBridge42
theorem q11EdgeS002G022082P03LogDown_exact : rdn (q11EdgeS002G022082P03LogArgument / pow2z q11EdgeS002G022082P03LogK) = q11EdgeS002G022082P03LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G022082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G022082P03LogK]
  have hBridge8 : pow2z q11EdgeS002G022082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G022082P03LogArgument = N3.frac (4982521914341578014394158619963231755312081) (1581954281266434338549763831317328001562500) := rfl
  have hInt10 : (1581954281266434338549763831317328001562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6327817125065737354199055325269312006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4982521914341578014394158619963231755312081 : Int) * 1 * (6327817125065737354199055325269312006250000 : Int) = (4982521914341578014394158619963231755312081 : Int) * 1581954281266434338549763831317328001562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G022082P03LogArgument / pow2z q11EdgeS002G022082P03LogK) = N3.frac (4982521914341578014394158619963231755312081) (6327817125065737354199055325269312006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6327817125065737354199055325269312006250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (865755231573 : Int) * 6327817125065737354199055325269312006250000 ≤ (4982521914341578014394158619963231755312081 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4417535950415835635342661991361941856711856 rfl
  have hInt18 : (4982521914341578014394158619963231755312081 : Int) * 1099511627776 < ((865755231573 : Int)+1) * 6327817125065737354199055325269312006250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1910281174649901718856393333907370149538143 rfl
  have hBridge19 : (rdn (q11EdgeS002G022082P03LogArgument / pow2z q11EdgeS002G022082P03LogK)) = N3.frac (865755231573) 1099511627776 := root129_rdn_cert (865755231573 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G022082P03LogDown = N3.frac (865755231573) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (865755231573 : Int) * 1099511627776 = (865755231573 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G022082P03LogArgument / pow2z q11EdgeS002G022082P03LogK)) = q11EdgeS002G022082P03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G022082P03LogUp_exact : rup (q11EdgeS002G022082P03LogArgument / pow2z q11EdgeS002G022082P03LogK) = q11EdgeS002G022082P03LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G022082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G022082P03LogK]
  have hBridge8 : pow2z q11EdgeS002G022082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G022082P03LogArgument = N3.frac (4982521914341578014394158619963231755312081) (1581954281266434338549763831317328001562500) := rfl
  have hInt10 : (1581954281266434338549763831317328001562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6327817125065737354199055325269312006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4982521914341578014394158619963231755312081 : Int) * 1 * (6327817125065737354199055325269312006250000 : Int) = (4982521914341578014394158619963231755312081 : Int) * 1581954281266434338549763831317328001562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G022082P03LogArgument / pow2z q11EdgeS002G022082P03LogK) = N3.frac (4982521914341578014394158619963231755312081) (6327817125065737354199055325269312006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6327817125065737354199055325269312006250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((865755231574 : Int)-1) * 6327817125065737354199055325269312006250000 < (4982521914341578014394158619963231755312081 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4417535950415835635342661991361941856711855 rfl
  have hInt18 : (4982521914341578014394158619963231755312081 : Int) * 1099511627776 ≤ (865755231574 : Int) * 6327817125065737354199055325269312006250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1910281174649901718856393333907370149538144 rfl
  have hBridge19 : (rup (q11EdgeS002G022082P03LogArgument / pow2z q11EdgeS002G022082P03LogK)) = N3.frac (865755231574) 1099511627776 := root129_rup_cert (865755231574 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G022082P03LogUp = N3.frac (432877615787) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (865755231574 : Int) * 549755813888 = (432877615787 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G022082P03LogArgument / pow2z q11EdgeS002G022082P03LogK)) = q11EdgeS002G022082P03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G022082P03LogY_exact : logCoordinate q11EdgeS002G022082P03LogDown = q11EdgeS002G022082P03LogY := by
  have hBridge1 : q11EdgeS002G022082P03LogDown = N3.frac (865755231573) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((865755231573 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-233756396203 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G022082P03LogDown - (1 : Rat)) = N3.frac (-233756396203) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((865755231573 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1965266859349 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G022082P03LogDown + (1 : Rat)) = N3.frac (1965266859349) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1965266859349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1965266859349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-233756396203 : Int) * 1099511627776 * (1965266859349 : Int) = (-233756396203 : Int) * 1099511627776 * (1965266859349 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G022082P03LogDown - (1 : Rat)) / (q11EdgeS002G022082P03LogDown + (1 : Rat))) = N3.frac (-233756396203) (1965266859349) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G022082P03LogDown = ((q11EdgeS002G022082P03LogDown - (1 : Rat)) / (q11EdgeS002G022082P03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G022082P03LogDown = N3.frac (-233756396203) (1965266859349) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G022082P03LogY = N3.frac (-233756396203) (1965266859349) := rfl
  have hInt23 : (1965266859349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1965266859349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-233756396203 : Int) * 1965266859349 = (-233756396203 : Int) * 1965266859349 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G022082P03LogDown = q11EdgeS002G022082P03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G022082P03LogH0 : Rat := ((272011087331544602708093658926211188273844978536447449989861240287055351519792408503543979142495032477150321630266802552292388 : Rat) / 270723440135150555642214323086035911390415308605353237560347045530922961702574246404015545315278156185445844598733374494485315)
def q11EdgeS002G022082P03LogH1 : Rat := ((23565132186974621299316276571055803319438372489682209873863613904967552268848809114859433909097144297 : Rat) / 70094315462716033562220633127025544141888148147455354911670659304513101263153035884994082324178388315)
def q11EdgeS002G022082P03LogH2 : Rat := ((3666779630845597124349532327156928237600869969398617679719442038449335488288 : Rat) / 18148458285451669116274219446151742593593410585222051902259413307402250891315)
def q11EdgeS002G022082P03LogH3 : Rat := ((135748830353119192629441723225171504317485783356445 : Rat) / 939781024936246530344616966759582111680019206398863)
def q11EdgeS002G022082P03LogH4 : Rat := ((3906980962536602622826972 : Rat) / 34760464456099339338334209)
def q11EdgeS002G022082P03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G022082P03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G022082P03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G022082P03LogP1 : Rat := ((54642052765813912817209 : Rat) / 3862273828455482148703801)
def q11EdgeS002G022082P03LogP2 : Rat := ((2985753930461991879433750410139787091046549681 : Rat) / 14917159125972167148327253440628287486984431847601)
def q11EdgeS002G022082P03LogP3 : Rat := ((163147723814040444496055672726186241718824860051169066196021890260329 : Rat) / 57614153287148155924680061733815055852677493921339847308760042245721431401)
def q11EdgeS002G022082P03LogP4 : Rat := ((8914726533269233039508249420090691288094148245973505303311918135261494789990102814801201761 : Rat) / 222521636389574709721335343260398552831390946499858269560859235887343178613184240904743118489455201)
def q11EdgeS002G022082P03LogP5 : Rat := ((487118957623698769883232077993445105734868119814785496814884741592510510714948052980563610005195326073574321905049 : Rat) / 859439492492541446483220073289002893302905741604295992255069985812453846674838877473065223223105257731574109837248807919001)
def q11EdgeS002G022082P03LogP6 : Rat := ((26617179785702419561540576248356872016265672021080010537736204506495986991697477592068919047892264848583584076655645026660465271391188241 : Rat) / 3319390658995004660678810556507305042534818555569898990388983574938747573143451536900227685800516078648033576858119096816354313724779533756348822801)
theorem q11EdgeS002G022082P03LogH6_exact : hsum (q11EdgeS002G022082P03LogY ^ 2) 6 0 = q11EdgeS002G022082P03LogH6 := by
  have hBridge1 : q11EdgeS002G022082P03LogY = N3.frac (-233756396203) (1965266859349) := rfl
  have hInt2 : (1965266859349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1965266859349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3862273828455482148703801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-233756396203 : Int) * (-233756396203 : Int) * (3862273828455482148703801 : Int) = (54642052765813912817209 : Int) * 1965266859349 * 1965266859349 := rfl
  have hBridge6 : (q11EdgeS002G022082P03LogY * q11EdgeS002G022082P03LogY) = N3.frac (54642052765813912817209) (3862273828455482148703801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G022082P03LogY ^ 2) = (q11EdgeS002G022082P03LogY * q11EdgeS002G022082P03LogY) := pow_two q11EdgeS002G022082P03LogY
  have hBridge8 : (q11EdgeS002G022082P03LogY ^ 2) = N3.frac (54642052765813912817209) (3862273828455482148703801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G022082P03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G022082P03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G022082P03LogH5_exact : hsum (q11EdgeS002G022082P03LogY ^ 2) 5 1 = q11EdgeS002G022082P03LogH5 := by
  have hBridge1 : q11EdgeS002G022082P03LogY = N3.frac (-233756396203) (1965266859349) := rfl
  have hInt2 : (1965266859349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1965266859349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3862273828455482148703801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-233756396203 : Int) * (-233756396203 : Int) * (3862273828455482148703801 : Int) = (54642052765813912817209 : Int) * 1965266859349 * 1965266859349 := rfl
  have hBridge6 : (q11EdgeS002G022082P03LogY * q11EdgeS002G022082P03LogY) = N3.frac (54642052765813912817209) (3862273828455482148703801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G022082P03LogY ^ 2) = (q11EdgeS002G022082P03LogY * q11EdgeS002G022082P03LogY) := pow_two q11EdgeS002G022082P03LogY
  have hBridge8 : (q11EdgeS002G022082P03LogY ^ 2) = N3.frac (54642052765813912817209) (3862273828455482148703801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G022082P03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G022082P03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3862273828455482148703801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (54642052765813912817209 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3862273828455482148703801 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G022082P03LogY ^ 2) * q11EdgeS002G022082P03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G022082P03LogY ^ 2) * q11EdgeS002G022082P03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G022082P03LogY ^ 2) * q11EdgeS002G022082P03LogH6)) = q11EdgeS002G022082P03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G022082P03LogY ^ 2) 5 0 q11EdgeS002G022082P03LogH6 q11EdgeS002G022082P03LogH5 q11EdgeS002G022082P03LogH6_exact hBridge32
theorem q11EdgeS002G022082P03LogH4_exact : hsum (q11EdgeS002G022082P03LogY ^ 2) 4 2 = q11EdgeS002G022082P03LogH4 := by
  have hBridge1 : q11EdgeS002G022082P03LogY = N3.frac (-233756396203) (1965266859349) := rfl
  have hInt2 : (1965266859349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1965266859349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3862273828455482148703801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-233756396203 : Int) * (-233756396203 : Int) * (3862273828455482148703801 : Int) = (54642052765813912817209 : Int) * 1965266859349 * 1965266859349 := rfl
  have hBridge6 : (q11EdgeS002G022082P03LogY * q11EdgeS002G022082P03LogY) = N3.frac (54642052765813912817209) (3862273828455482148703801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G022082P03LogY ^ 2) = (q11EdgeS002G022082P03LogY * q11EdgeS002G022082P03LogY) := pow_two q11EdgeS002G022082P03LogY
  have hBridge8 : (q11EdgeS002G022082P03LogY ^ 2) = N3.frac (54642052765813912817209) (3862273828455482148703801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G022082P03LogH4 = N3.frac (3906980962536602622826972) (34760464456099339338334209) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G022082P03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3862273828455482148703801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3862273828455482148703801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (54642052765813912817209 : Int) * (1 : Int) * (3862273828455482148703801 : Int) = (4967459342346719347019 : Int) * 3862273828455482148703801 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G022082P03LogY ^ 2) * q11EdgeS002G022082P03LogH5) = N3.frac (4967459342346719347019) (3862273828455482148703801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3862273828455482148703801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (34760464456099339338334209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3862273828455482148703801 + (4967459342346719347019 : Int) * 9) * (34760464456099339338334209 : Int) = (3906980962536602622826972 : Int) * 9 * 3862273828455482148703801 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G022082P03LogY ^ 2) * q11EdgeS002G022082P03LogH5)) = N3.frac (3906980962536602622826972) (34760464456099339338334209) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (34760464456099339338334209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (34760464456099339338334209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3906980962536602622826972 : Int) * 34760464456099339338334209 = (3906980962536602622826972 : Int) * 34760464456099339338334209 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G022082P03LogY ^ 2) * q11EdgeS002G022082P03LogH5)) = q11EdgeS002G022082P03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G022082P03LogY ^ 2) 4 1 q11EdgeS002G022082P03LogH5 q11EdgeS002G022082P03LogH4 q11EdgeS002G022082P03LogH5_exact hBridge32
theorem q11EdgeS002G022082P03LogH3_exact : hsum (q11EdgeS002G022082P03LogY ^ 2) 3 3 = q11EdgeS002G022082P03LogH3 := by
  have hBridge1 : q11EdgeS002G022082P03LogY = N3.frac (-233756396203) (1965266859349) := rfl
  have hInt2 : (1965266859349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1965266859349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3862273828455482148703801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-233756396203 : Int) * (-233756396203 : Int) * (3862273828455482148703801 : Int) = (54642052765813912817209 : Int) * 1965266859349 * 1965266859349 := rfl
  have hBridge6 : (q11EdgeS002G022082P03LogY * q11EdgeS002G022082P03LogY) = N3.frac (54642052765813912817209) (3862273828455482148703801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G022082P03LogY ^ 2) = (q11EdgeS002G022082P03LogY * q11EdgeS002G022082P03LogY) := pow_two q11EdgeS002G022082P03LogY
  have hBridge8 : (q11EdgeS002G022082P03LogY ^ 2) = N3.frac (54642052765813912817209) (3862273828455482148703801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G022082P03LogH3 = N3.frac (135748830353119192629441723225171504317485783356445) (939781024936246530344616966759582111680019206398863) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G022082P03LogH4 = N3.frac (3906980962536602622826972) (34760464456099339338334209) := rfl
  have hInt19 : (3862273828455482148703801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (34760464456099339338334209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (134254432133749504334945280965654587382859886628409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (54642052765813912817209 : Int) * (3906980962536602622826972 : Int) * (134254432133749504334945280965654587382859886628409 : Int) = (213485459909955470642348894216702419232270961148 : Int) * 3862273828455482148703801 * 34760464456099339338334209 := rfl
  have hBridge23 : ((q11EdgeS002G022082P03LogY ^ 2) * q11EdgeS002G022082P03LogH4) = N3.frac (213485459909955470642348894216702419232270961148) (134254432133749504334945280965654587382859886628409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (134254432133749504334945280965654587382859886628409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (939781024936246530344616966759582111680019206398863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 134254432133749504334945280965654587382859886628409 + (213485459909955470642348894216702419232270961148 : Int) * 7) * (939781024936246530344616966759582111680019206398863 : Int) = (135748830353119192629441723225171504317485783356445 : Int) * 7 * 134254432133749504334945280965654587382859886628409 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G022082P03LogY ^ 2) * q11EdgeS002G022082P03LogH4)) = N3.frac (135748830353119192629441723225171504317485783356445) (939781024936246530344616966759582111680019206398863) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (939781024936246530344616966759582111680019206398863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (939781024936246530344616966759582111680019206398863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (135748830353119192629441723225171504317485783356445 : Int) * 939781024936246530344616966759582111680019206398863 = (135748830353119192629441723225171504317485783356445 : Int) * 939781024936246530344616966759582111680019206398863 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G022082P03LogY ^ 2) * q11EdgeS002G022082P03LogH4)) = q11EdgeS002G022082P03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G022082P03LogY ^ 2) 3 2 q11EdgeS002G022082P03LogH4 q11EdgeS002G022082P03LogH3 q11EdgeS002G022082P03LogH4_exact hBridge32
theorem q11EdgeS002G022082P03LogH2_exact : hsum (q11EdgeS002G022082P03LogY ^ 2) 2 4 = q11EdgeS002G022082P03LogH2 := by
  have hBridge1 : q11EdgeS002G022082P03LogY = N3.frac (-233756396203) (1965266859349) := rfl
  have hInt2 : (1965266859349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1965266859349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3862273828455482148703801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-233756396203 : Int) * (-233756396203 : Int) * (3862273828455482148703801 : Int) = (54642052765813912817209 : Int) * 1965266859349 * 1965266859349 := rfl
  have hBridge6 : (q11EdgeS002G022082P03LogY * q11EdgeS002G022082P03LogY) = N3.frac (54642052765813912817209) (3862273828455482148703801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G022082P03LogY ^ 2) = (q11EdgeS002G022082P03LogY * q11EdgeS002G022082P03LogY) := pow_two q11EdgeS002G022082P03LogY
  have hBridge8 : (q11EdgeS002G022082P03LogY ^ 2) = N3.frac (54642052765813912817209) (3862273828455482148703801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G022082P03LogH2 = N3.frac (3666779630845597124349532327156928237600869969398617679719442038449335488288) (18148458285451669116274219446151742593593410585222051902259413307402250891315) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G022082P03LogH3 = N3.frac (135748830353119192629441723225171504317485783356445) (939781024936246530344616966759582111680019206398863) := rfl
  have hInt19 : (3862273828455482148703801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (939781024936246530344616966759582111680019206398863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3629691657090333823254843889230348518718682117044410380451882661480450178263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (54642052765813912817209 : Int) * (135748830353119192629441723225171504317485783356445 : Int) * (3629691657090333823254843889230348518718682117044410380451882661480450178263 : Int) = (7417594751052660218937687585315943776437570470841459853511875393777062005 : Int) * 3862273828455482148703801 * 939781024936246530344616966759582111680019206398863 := rfl
  have hBridge23 : ((q11EdgeS002G022082P03LogY ^ 2) * q11EdgeS002G022082P03LogH3) = N3.frac (7417594751052660218937687585315943776437570470841459853511875393777062005) (3629691657090333823254843889230348518718682117044410380451882661480450178263) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3629691657090333823254843889230348518718682117044410380451882661480450178263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (18148458285451669116274219446151742593593410585222051902259413307402250891315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3629691657090333823254843889230348518718682117044410380451882661480450178263 + (7417594751052660218937687585315943776437570470841459853511875393777062005 : Int) * 5) * (18148458285451669116274219446151742593593410585222051902259413307402250891315 : Int) = (3666779630845597124349532327156928237600869969398617679719442038449335488288 : Int) * 5 * 3629691657090333823254843889230348518718682117044410380451882661480450178263 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G022082P03LogY ^ 2) * q11EdgeS002G022082P03LogH3)) = N3.frac (3666779630845597124349532327156928237600869969398617679719442038449335488288) (18148458285451669116274219446151742593593410585222051902259413307402250891315) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (18148458285451669116274219446151742593593410585222051902259413307402250891315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (18148458285451669116274219446151742593593410585222051902259413307402250891315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3666779630845597124349532327156928237600869969398617679719442038449335488288 : Int) * 18148458285451669116274219446151742593593410585222051902259413307402250891315 = (3666779630845597124349532327156928237600869969398617679719442038449335488288 : Int) * 18148458285451669116274219446151742593593410585222051902259413307402250891315 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G022082P03LogY ^ 2) * q11EdgeS002G022082P03LogH3)) = q11EdgeS002G022082P03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G022082P03LogY ^ 2) 2 3 q11EdgeS002G022082P03LogH3 q11EdgeS002G022082P03LogH2 q11EdgeS002G022082P03LogH3_exact hBridge32
theorem q11EdgeS002G022082P03LogH1_exact : hsum (q11EdgeS002G022082P03LogY ^ 2) 1 5 = q11EdgeS002G022082P03LogH1 := by
  have hBridge1 : q11EdgeS002G022082P03LogY = N3.frac (-233756396203) (1965266859349) := rfl
  have hInt2 : (1965266859349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1965266859349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3862273828455482148703801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-233756396203 : Int) * (-233756396203 : Int) * (3862273828455482148703801 : Int) = (54642052765813912817209 : Int) * 1965266859349 * 1965266859349 := rfl
  have hBridge6 : (q11EdgeS002G022082P03LogY * q11EdgeS002G022082P03LogY) = N3.frac (54642052765813912817209) (3862273828455482148703801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G022082P03LogY ^ 2) = (q11EdgeS002G022082P03LogY * q11EdgeS002G022082P03LogY) := pow_two q11EdgeS002G022082P03LogY
  have hBridge8 : (q11EdgeS002G022082P03LogY ^ 2) = N3.frac (54642052765813912817209) (3862273828455482148703801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G022082P03LogH1 = N3.frac (23565132186974621299316276571055803319438372489682209873863613904967552268848809114859433909097144297) (70094315462716033562220633127025544141888148147455354911670659304513101263153035884994082324178388315) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G022082P03LogH2 = N3.frac (3666779630845597124349532327156928237600869969398617679719442038449335488288) (18148458285451669116274219446151742593593410585222051902259413307402250891315) := rfl
  have hInt19 : (3862273828455482148703801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (18148458285451669116274219446151742593593410585222051902259413307402250891315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (70094315462716033562220633127025544141888148147455354911670659304513101263153035884994082324178388315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (54642052765813912817209 : Int) * (3666779630845597124349532327156928237600869969398617679719442038449335488288 : Int) * (70094315462716033562220633127025544141888148147455354911670659304513101263153035884994082324178388315 : Int) = (200360366069276778576065528713955272142323107197091569973394136796518514464463819861406467704348192 : Int) * 3862273828455482148703801 * 18148458285451669116274219446151742593593410585222051902259413307402250891315 := rfl
  have hBridge23 : ((q11EdgeS002G022082P03LogY ^ 2) * q11EdgeS002G022082P03LogH2) = N3.frac (200360366069276778576065528713955272142323107197091569973394136796518514464463819861406467704348192) (70094315462716033562220633127025544141888148147455354911670659304513101263153035884994082324178388315) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (70094315462716033562220633127025544141888148147455354911670659304513101263153035884994082324178388315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (70094315462716033562220633127025544141888148147455354911670659304513101263153035884994082324178388315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 70094315462716033562220633127025544141888148147455354911670659304513101263153035884994082324178388315 + (200360366069276778576065528713955272142323107197091569973394136796518514464463819861406467704348192 : Int) * 3) * (70094315462716033562220633127025544141888148147455354911670659304513101263153035884994082324178388315 : Int) = (23565132186974621299316276571055803319438372489682209873863613904967552268848809114859433909097144297 : Int) * 3 * 70094315462716033562220633127025544141888148147455354911670659304513101263153035884994082324178388315 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G022082P03LogY ^ 2) * q11EdgeS002G022082P03LogH2)) = N3.frac (23565132186974621299316276571055803319438372489682209873863613904967552268848809114859433909097144297) (70094315462716033562220633127025544141888148147455354911670659304513101263153035884994082324178388315) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (70094315462716033562220633127025544141888148147455354911670659304513101263153035884994082324178388315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (70094315462716033562220633127025544141888148147455354911670659304513101263153035884994082324178388315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (23565132186974621299316276571055803319438372489682209873863613904967552268848809114859433909097144297 : Int) * 70094315462716033562220633127025544141888148147455354911670659304513101263153035884994082324178388315 = (23565132186974621299316276571055803319438372489682209873863613904967552268848809114859433909097144297 : Int) * 70094315462716033562220633127025544141888148147455354911670659304513101263153035884994082324178388315 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G022082P03LogY ^ 2) * q11EdgeS002G022082P03LogH2)) = q11EdgeS002G022082P03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G022082P03LogY ^ 2) 1 4 q11EdgeS002G022082P03LogH2 q11EdgeS002G022082P03LogH1 q11EdgeS002G022082P03LogH2_exact hBridge32
theorem q11EdgeS002G022082P03LogH0_exact : hsum (q11EdgeS002G022082P03LogY ^ 2) 0 6 = q11EdgeS002G022082P03LogH0 := by
  have hBridge1 : q11EdgeS002G022082P03LogY = N3.frac (-233756396203) (1965266859349) := rfl
  have hInt2 : (1965266859349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1965266859349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3862273828455482148703801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-233756396203 : Int) * (-233756396203 : Int) * (3862273828455482148703801 : Int) = (54642052765813912817209 : Int) * 1965266859349 * 1965266859349 := rfl
  have hBridge6 : (q11EdgeS002G022082P03LogY * q11EdgeS002G022082P03LogY) = N3.frac (54642052765813912817209) (3862273828455482148703801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G022082P03LogY ^ 2) = (q11EdgeS002G022082P03LogY * q11EdgeS002G022082P03LogY) := pow_two q11EdgeS002G022082P03LogY
  have hBridge8 : (q11EdgeS002G022082P03LogY ^ 2) = N3.frac (54642052765813912817209) (3862273828455482148703801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G022082P03LogH0 = N3.frac (272011087331544602708093658926211188273844978536447449989861240287055351519792408503543979142495032477150321630266802552292388) (270723440135150555642214323086035911390415308605353237560347045530922961702574246404015545315278156185445844598733374494485315) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G022082P03LogH1 = N3.frac (23565132186974621299316276571055803319438372489682209873863613904967552268848809114859433909097144297) (70094315462716033562220633127025544141888148147455354911670659304513101263153035884994082324178388315) := rfl
  have hInt19 : (3862273828455482148703801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (70094315462716033562220633127025544141888148147455354911670659304513101263153035884994082324178388315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (270723440135150555642214323086035911390415308605353237560347045530922961702574246404015545315278156185445844598733374494485315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (54642052765813912817209 : Int) * (23565132186974621299316276571055803319438372489682209873863613904967552268848809114859433909097144297 : Int) * (270723440135150555642214323086035911390415308605353237560347045530922961702574246404015545315278156185445844598733374494485315 : Int) = (1287647196394047065879335840175276883429669931094212429514194756132389817218162099528433827216876291704477031533428057807073 : Int) * 3862273828455482148703801 * 70094315462716033562220633127025544141888148147455354911670659304513101263153035884994082324178388315 := rfl
  have hBridge23 : ((q11EdgeS002G022082P03LogY ^ 2) * q11EdgeS002G022082P03LogH1) = N3.frac (1287647196394047065879335840175276883429669931094212429514194756132389817218162099528433827216876291704477031533428057807073) (270723440135150555642214323086035911390415308605353237560347045530922961702574246404015545315278156185445844598733374494485315) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (270723440135150555642214323086035911390415308605353237560347045530922961702574246404015545315278156185445844598733374494485315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (270723440135150555642214323086035911390415308605353237560347045530922961702574246404015545315278156185445844598733374494485315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 270723440135150555642214323086035911390415308605353237560347045530922961702574246404015545315278156185445844598733374494485315 + (1287647196394047065879335840175276883429669931094212429514194756132389817218162099528433827216876291704477031533428057807073 : Int) * 1) * (270723440135150555642214323086035911390415308605353237560347045530922961702574246404015545315278156185445844598733374494485315 : Int) = (272011087331544602708093658926211188273844978536447449989861240287055351519792408503543979142495032477150321630266802552292388 : Int) * 1 * 270723440135150555642214323086035911390415308605353237560347045530922961702574246404015545315278156185445844598733374494485315 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G022082P03LogY ^ 2) * q11EdgeS002G022082P03LogH1)) = N3.frac (272011087331544602708093658926211188273844978536447449989861240287055351519792408503543979142495032477150321630266802552292388) (270723440135150555642214323086035911390415308605353237560347045530922961702574246404015545315278156185445844598733374494485315) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (270723440135150555642214323086035911390415308605353237560347045530922961702574246404015545315278156185445844598733374494485315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (270723440135150555642214323086035911390415308605353237560347045530922961702574246404015545315278156185445844598733374494485315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (272011087331544602708093658926211188273844978536447449989861240287055351519792408503543979142495032477150321630266802552292388 : Int) * 270723440135150555642214323086035911390415308605353237560347045530922961702574246404015545315278156185445844598733374494485315 = (272011087331544602708093658926211188273844978536447449989861240287055351519792408503543979142495032477150321630266802552292388 : Int) * 270723440135150555642214323086035911390415308605353237560347045530922961702574246404015545315278156185445844598733374494485315 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G022082P03LogY ^ 2) * q11EdgeS002G022082P03LogH1)) = q11EdgeS002G022082P03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G022082P03LogY ^ 2) 0 5 q11EdgeS002G022082P03LogH1 q11EdgeS002G022082P03LogH0 q11EdgeS002G022082P03LogH1_exact hBridge32
theorem q11EdgeS002G022082P03LogP0_exact : (q11EdgeS002G022082P03LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G022082P03LogP0 := by
  have hBridge1 : q11EdgeS002G022082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G022082P03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G022082P03LogP1_exact : (q11EdgeS002G022082P03LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G022082P03LogP1 := by
  have hBridge1 : q11EdgeS002G022082P03LogP1 = N3.frac (54642052765813912817209) (3862273828455482148703801) := rfl
  have hBridge2 : q11EdgeS002G022082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G022082P03LogY = N3.frac (-233756396203) (1965266859349) := rfl
  have hInt4 : (1965266859349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1965266859349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3862273828455482148703801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-233756396203 : Int) * (-233756396203 : Int) * (3862273828455482148703801 : Int) = (54642052765813912817209 : Int) * 1965266859349 * 1965266859349 := rfl
  have hBridge8 : (q11EdgeS002G022082P03LogY * q11EdgeS002G022082P03LogY) = N3.frac (54642052765813912817209) (3862273828455482148703801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G022082P03LogY ^ 2) = (q11EdgeS002G022082P03LogY * q11EdgeS002G022082P03LogY) := pow_two q11EdgeS002G022082P03LogY
  have hBridge10 : (q11EdgeS002G022082P03LogY ^ 2) = N3.frac (54642052765813912817209) (3862273828455482148703801) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3862273828455482148703801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3862273828455482148703801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (54642052765813912817209 : Int) * (3862273828455482148703801 : Int) = (54642052765813912817209 : Int) * 1 * 3862273828455482148703801 := rfl
  have hBridge15 : (q11EdgeS002G022082P03LogP0 * (q11EdgeS002G022082P03LogY ^ 2)) = N3.frac (54642052765813912817209) (3862273828455482148703801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3862273828455482148703801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3862273828455482148703801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (54642052765813912817209 : Int) * 3862273828455482148703801 = (54642052765813912817209 : Int) * 3862273828455482148703801 := rfl
  have hBridge19 : (q11EdgeS002G022082P03LogP0 * (q11EdgeS002G022082P03LogY ^ 2)) = q11EdgeS002G022082P03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G022082P03LogY ^ 2) 0 q11EdgeS002G022082P03LogP0 q11EdgeS002G022082P03LogP1 q11EdgeS002G022082P03LogP0_exact hBridge19
theorem q11EdgeS002G022082P03LogP2_exact : (q11EdgeS002G022082P03LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G022082P03LogP2 := by
  have hBridge1 : q11EdgeS002G022082P03LogP2 = N3.frac (2985753930461991879433750410139787091046549681) (14917159125972167148327253440628287486984431847601) := rfl
  have hBridge2 : q11EdgeS002G022082P03LogP1 = N3.frac (54642052765813912817209) (3862273828455482148703801) := rfl
  have hBridge3 : q11EdgeS002G022082P03LogY = N3.frac (-233756396203) (1965266859349) := rfl
  have hInt4 : (1965266859349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1965266859349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3862273828455482148703801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-233756396203 : Int) * (-233756396203 : Int) * (3862273828455482148703801 : Int) = (54642052765813912817209 : Int) * 1965266859349 * 1965266859349 := rfl
  have hBridge8 : (q11EdgeS002G022082P03LogY * q11EdgeS002G022082P03LogY) = N3.frac (54642052765813912817209) (3862273828455482148703801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G022082P03LogY ^ 2) = (q11EdgeS002G022082P03LogY * q11EdgeS002G022082P03LogY) := pow_two q11EdgeS002G022082P03LogY
  have hBridge10 : (q11EdgeS002G022082P03LogY ^ 2) = N3.frac (54642052765813912817209) (3862273828455482148703801) := hBridge9.trans hBridge8
  have hInt11 : (3862273828455482148703801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3862273828455482148703801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (14917159125972167148327253440628287486984431847601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (54642052765813912817209 : Int) * (54642052765813912817209 : Int) * (14917159125972167148327253440628287486984431847601 : Int) = (2985753930461991879433750410139787091046549681 : Int) * 3862273828455482148703801 * 3862273828455482148703801 := rfl
  have hBridge15 : (q11EdgeS002G022082P03LogP1 * (q11EdgeS002G022082P03LogY ^ 2)) = N3.frac (2985753930461991879433750410139787091046549681) (14917159125972167148327253440628287486984431847601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (14917159125972167148327253440628287486984431847601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (14917159125972167148327253440628287486984431847601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2985753930461991879433750410139787091046549681 : Int) * 14917159125972167148327253440628287486984431847601 = (2985753930461991879433750410139787091046549681 : Int) * 14917159125972167148327253440628287486984431847601 := rfl
  have hBridge19 : (q11EdgeS002G022082P03LogP1 * (q11EdgeS002G022082P03LogY ^ 2)) = q11EdgeS002G022082P03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G022082P03LogY ^ 2) 1 q11EdgeS002G022082P03LogP1 q11EdgeS002G022082P03LogP2 q11EdgeS002G022082P03LogP1_exact hBridge19
theorem q11EdgeS002G022082P03LogP3_exact : (q11EdgeS002G022082P03LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G022082P03LogP3 := by
  have hBridge1 : q11EdgeS002G022082P03LogP3 = N3.frac (163147723814040444496055672726186241718824860051169066196021890260329) (57614153287148155924680061733815055852677493921339847308760042245721431401) := rfl
  have hBridge2 : q11EdgeS002G022082P03LogP2 = N3.frac (2985753930461991879433750410139787091046549681) (14917159125972167148327253440628287486984431847601) := rfl
  have hBridge3 : q11EdgeS002G022082P03LogY = N3.frac (-233756396203) (1965266859349) := rfl
  have hInt4 : (1965266859349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1965266859349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3862273828455482148703801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-233756396203 : Int) * (-233756396203 : Int) * (3862273828455482148703801 : Int) = (54642052765813912817209 : Int) * 1965266859349 * 1965266859349 := rfl
  have hBridge8 : (q11EdgeS002G022082P03LogY * q11EdgeS002G022082P03LogY) = N3.frac (54642052765813912817209) (3862273828455482148703801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G022082P03LogY ^ 2) = (q11EdgeS002G022082P03LogY * q11EdgeS002G022082P03LogY) := pow_two q11EdgeS002G022082P03LogY
  have hBridge10 : (q11EdgeS002G022082P03LogY ^ 2) = N3.frac (54642052765813912817209) (3862273828455482148703801) := hBridge9.trans hBridge8
  have hInt11 : (14917159125972167148327253440628287486984431847601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3862273828455482148703801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (57614153287148155924680061733815055852677493921339847308760042245721431401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2985753930461991879433750410139787091046549681 : Int) * (54642052765813912817209 : Int) * (57614153287148155924680061733815055852677493921339847308760042245721431401 : Int) = (163147723814040444496055672726186241718824860051169066196021890260329 : Int) * 14917159125972167148327253440628287486984431847601 * 3862273828455482148703801 := rfl
  have hBridge15 : (q11EdgeS002G022082P03LogP2 * (q11EdgeS002G022082P03LogY ^ 2)) = N3.frac (163147723814040444496055672726186241718824860051169066196021890260329) (57614153287148155924680061733815055852677493921339847308760042245721431401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (57614153287148155924680061733815055852677493921339847308760042245721431401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (57614153287148155924680061733815055852677493921339847308760042245721431401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (163147723814040444496055672726186241718824860051169066196021890260329 : Int) * 57614153287148155924680061733815055852677493921339847308760042245721431401 = (163147723814040444496055672726186241718824860051169066196021890260329 : Int) * 57614153287148155924680061733815055852677493921339847308760042245721431401 := rfl
  have hBridge19 : (q11EdgeS002G022082P03LogP2 * (q11EdgeS002G022082P03LogY ^ 2)) = q11EdgeS002G022082P03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G022082P03LogY ^ 2) 2 q11EdgeS002G022082P03LogP2 q11EdgeS002G022082P03LogP3 q11EdgeS002G022082P03LogP2_exact hBridge19
theorem q11EdgeS002G022082P03LogP4_exact : (q11EdgeS002G022082P03LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G022082P03LogP4 := by
  have hBridge1 : q11EdgeS002G022082P03LogP4 = N3.frac (8914726533269233039508249420090691288094148245973505303311918135261494789990102814801201761) (222521636389574709721335343260398552831390946499858269560859235887343178613184240904743118489455201) := rfl
  have hBridge2 : q11EdgeS002G022082P03LogP3 = N3.frac (163147723814040444496055672726186241718824860051169066196021890260329) (57614153287148155924680061733815055852677493921339847308760042245721431401) := rfl
  have hBridge3 : q11EdgeS002G022082P03LogY = N3.frac (-233756396203) (1965266859349) := rfl
  have hInt4 : (1965266859349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1965266859349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3862273828455482148703801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-233756396203 : Int) * (-233756396203 : Int) * (3862273828455482148703801 : Int) = (54642052765813912817209 : Int) * 1965266859349 * 1965266859349 := rfl
  have hBridge8 : (q11EdgeS002G022082P03LogY * q11EdgeS002G022082P03LogY) = N3.frac (54642052765813912817209) (3862273828455482148703801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G022082P03LogY ^ 2) = (q11EdgeS002G022082P03LogY * q11EdgeS002G022082P03LogY) := pow_two q11EdgeS002G022082P03LogY
  have hBridge10 : (q11EdgeS002G022082P03LogY ^ 2) = N3.frac (54642052765813912817209) (3862273828455482148703801) := hBridge9.trans hBridge8
  have hInt11 : (57614153287148155924680061733815055852677493921339847308760042245721431401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3862273828455482148703801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (222521636389574709721335343260398552831390946499858269560859235887343178613184240904743118489455201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (163147723814040444496055672726186241718824860051169066196021890260329 : Int) * (54642052765813912817209 : Int) * (222521636389574709721335343260398552831390946499858269560859235887343178613184240904743118489455201 : Int) = (8914726533269233039508249420090691288094148245973505303311918135261494789990102814801201761 : Int) * 57614153287148155924680061733815055852677493921339847308760042245721431401 * 3862273828455482148703801 := rfl
  have hBridge15 : (q11EdgeS002G022082P03LogP3 * (q11EdgeS002G022082P03LogY ^ 2)) = N3.frac (8914726533269233039508249420090691288094148245973505303311918135261494789990102814801201761) (222521636389574709721335343260398552831390946499858269560859235887343178613184240904743118489455201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (222521636389574709721335343260398552831390946499858269560859235887343178613184240904743118489455201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (222521636389574709721335343260398552831390946499858269560859235887343178613184240904743118489455201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8914726533269233039508249420090691288094148245973505303311918135261494789990102814801201761 : Int) * 222521636389574709721335343260398552831390946499858269560859235887343178613184240904743118489455201 = (8914726533269233039508249420090691288094148245973505303311918135261494789990102814801201761 : Int) * 222521636389574709721335343260398552831390946499858269560859235887343178613184240904743118489455201 := rfl
  have hBridge19 : (q11EdgeS002G022082P03LogP3 * (q11EdgeS002G022082P03LogY ^ 2)) = q11EdgeS002G022082P03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G022082P03LogY ^ 2) 3 q11EdgeS002G022082P03LogP3 q11EdgeS002G022082P03LogP4 q11EdgeS002G022082P03LogP3_exact hBridge19
theorem q11EdgeS002G022082P03LogP5_exact : (q11EdgeS002G022082P03LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G022082P03LogP5 := by
  have hBridge1 : q11EdgeS002G022082P03LogP5 = N3.frac (487118957623698769883232077993445105734868119814785496814884741592510510714948052980563610005195326073574321905049) (859439492492541446483220073289002893302905741604295992255069985812453846674838877473065223223105257731574109837248807919001) := rfl
  have hBridge2 : q11EdgeS002G022082P03LogP4 = N3.frac (8914726533269233039508249420090691288094148245973505303311918135261494789990102814801201761) (222521636389574709721335343260398552831390946499858269560859235887343178613184240904743118489455201) := rfl
  have hBridge3 : q11EdgeS002G022082P03LogY = N3.frac (-233756396203) (1965266859349) := rfl
  have hInt4 : (1965266859349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1965266859349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3862273828455482148703801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-233756396203 : Int) * (-233756396203 : Int) * (3862273828455482148703801 : Int) = (54642052765813912817209 : Int) * 1965266859349 * 1965266859349 := rfl
  have hBridge8 : (q11EdgeS002G022082P03LogY * q11EdgeS002G022082P03LogY) = N3.frac (54642052765813912817209) (3862273828455482148703801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G022082P03LogY ^ 2) = (q11EdgeS002G022082P03LogY * q11EdgeS002G022082P03LogY) := pow_two q11EdgeS002G022082P03LogY
  have hBridge10 : (q11EdgeS002G022082P03LogY ^ 2) = N3.frac (54642052765813912817209) (3862273828455482148703801) := hBridge9.trans hBridge8
  have hInt11 : (222521636389574709721335343260398552831390946499858269560859235887343178613184240904743118489455201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3862273828455482148703801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (859439492492541446483220073289002893302905741604295992255069985812453846674838877473065223223105257731574109837248807919001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8914726533269233039508249420090691288094148245973505303311918135261494789990102814801201761 : Int) * (54642052765813912817209 : Int) * (859439492492541446483220073289002893302905741604295992255069985812453846674838877473065223223105257731574109837248807919001 : Int) = (487118957623698769883232077993445105734868119814785496814884741592510510714948052980563610005195326073574321905049 : Int) * 222521636389574709721335343260398552831390946499858269560859235887343178613184240904743118489455201 * 3862273828455482148703801 := rfl
  have hBridge15 : (q11EdgeS002G022082P03LogP4 * (q11EdgeS002G022082P03LogY ^ 2)) = N3.frac (487118957623698769883232077993445105734868119814785496814884741592510510714948052980563610005195326073574321905049) (859439492492541446483220073289002893302905741604295992255069985812453846674838877473065223223105257731574109837248807919001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (859439492492541446483220073289002893302905741604295992255069985812453846674838877473065223223105257731574109837248807919001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (859439492492541446483220073289002893302905741604295992255069985812453846674838877473065223223105257731574109837248807919001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (487118957623698769883232077993445105734868119814785496814884741592510510714948052980563610005195326073574321905049 : Int) * 859439492492541446483220073289002893302905741604295992255069985812453846674838877473065223223105257731574109837248807919001 = (487118957623698769883232077993445105734868119814785496814884741592510510714948052980563610005195326073574321905049 : Int) * 859439492492541446483220073289002893302905741604295992255069985812453846674838877473065223223105257731574109837248807919001 := rfl
  have hBridge19 : (q11EdgeS002G022082P03LogP4 * (q11EdgeS002G022082P03LogY ^ 2)) = q11EdgeS002G022082P03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G022082P03LogY ^ 2) 4 q11EdgeS002G022082P03LogP4 q11EdgeS002G022082P03LogP5 q11EdgeS002G022082P03LogP4_exact hBridge19
theorem q11EdgeS002G022082P03LogP6_exact : (q11EdgeS002G022082P03LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G022082P03LogP6 := by
  have hBridge1 : q11EdgeS002G022082P03LogP6 = N3.frac (26617179785702419561540576248356872016265672021080010537736204506495986991697477592068919047892264848583584076655645026660465271391188241) (3319390658995004660678810556507305042534818555569898990388983574938747573143451536900227685800516078648033576858119096816354313724779533756348822801) := rfl
  have hBridge2 : q11EdgeS002G022082P03LogP5 = N3.frac (487118957623698769883232077993445105734868119814785496814884741592510510714948052980563610005195326073574321905049) (859439492492541446483220073289002893302905741604295992255069985812453846674838877473065223223105257731574109837248807919001) := rfl
  have hBridge3 : q11EdgeS002G022082P03LogY = N3.frac (-233756396203) (1965266859349) := rfl
  have hInt4 : (1965266859349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1965266859349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3862273828455482148703801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-233756396203 : Int) * (-233756396203 : Int) * (3862273828455482148703801 : Int) = (54642052765813912817209 : Int) * 1965266859349 * 1965266859349 := rfl
  have hBridge8 : (q11EdgeS002G022082P03LogY * q11EdgeS002G022082P03LogY) = N3.frac (54642052765813912817209) (3862273828455482148703801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G022082P03LogY ^ 2) = (q11EdgeS002G022082P03LogY * q11EdgeS002G022082P03LogY) := pow_two q11EdgeS002G022082P03LogY
  have hBridge10 : (q11EdgeS002G022082P03LogY ^ 2) = N3.frac (54642052765813912817209) (3862273828455482148703801) := hBridge9.trans hBridge8
  have hInt11 : (859439492492541446483220073289002893302905741604295992255069985812453846674838877473065223223105257731574109837248807919001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3862273828455482148703801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3319390658995004660678810556507305042534818555569898990388983574938747573143451536900227685800516078648033576858119096816354313724779533756348822801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (487118957623698769883232077993445105734868119814785496814884741592510510714948052980563610005195326073574321905049 : Int) * (54642052765813912817209 : Int) * (3319390658995004660678810556507305042534818555569898990388983574938747573143451536900227685800516078648033576858119096816354313724779533756348822801 : Int) = (26617179785702419561540576248356872016265672021080010537736204506495986991697477592068919047892264848583584076655645026660465271391188241 : Int) * 859439492492541446483220073289002893302905741604295992255069985812453846674838877473065223223105257731574109837248807919001 * 3862273828455482148703801 := rfl
  have hBridge15 : (q11EdgeS002G022082P03LogP5 * (q11EdgeS002G022082P03LogY ^ 2)) = N3.frac (26617179785702419561540576248356872016265672021080010537736204506495986991697477592068919047892264848583584076655645026660465271391188241) (3319390658995004660678810556507305042534818555569898990388983574938747573143451536900227685800516078648033576858119096816354313724779533756348822801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3319390658995004660678810556507305042534818555569898990388983574938747573143451536900227685800516078648033576858119096816354313724779533756348822801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3319390658995004660678810556507305042534818555569898990388983574938747573143451536900227685800516078648033576858119096816354313724779533756348822801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (26617179785702419561540576248356872016265672021080010537736204506495986991697477592068919047892264848583584076655645026660465271391188241 : Int) * 3319390658995004660678810556507305042534818555569898990388983574938747573143451536900227685800516078648033576858119096816354313724779533756348822801 = (26617179785702419561540576248356872016265672021080010537736204506495986991697477592068919047892264848583584076655645026660465271391188241 : Int) * 3319390658995004660678810556507305042534818555569898990388983574938747573143451536900227685800516078648033576858119096816354313724779533756348822801 := rfl
  have hBridge19 : (q11EdgeS002G022082P03LogP5 * (q11EdgeS002G022082P03LogY ^ 2)) = q11EdgeS002G022082P03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G022082P03LogY ^ 2) 5 q11EdgeS002G022082P03LogP5 q11EdgeS002G022082P03LogP6 q11EdgeS002G022082P03LogP5_exact hBridge19
def q11EdgeS002G022082P03LogPositive : QI := ⟨((630721212293 : Rat) / 549755813888), ((78840151537 : Rat) / 68719476736)⟩
theorem q11EdgeS002G022082P03LogPositive_exact : logPos q11EdgeS002G022082P03LogArgument q11EdgeS002G022082P03LogK = q11EdgeS002G022082P03LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G022082P03LogArgument q11EdgeS002G022082P03LogK q11EdgeS002G022082P03LogDown q11EdgeS002G022082P03LogUp q11EdgeS002G022082P03LogY q11EdgeS002G022082P03LogH0 q11EdgeS002G022082P03LogP6 q11EdgeS002G022082P03LogPositive
    q11EdgeS002G022082P03LogDown_exact q11EdgeS002G022082P03LogUp_exact q11EdgeS002G022082P03LogY_exact q11EdgeS002G022082P03LogH0_exact q11EdgeS002G022082P03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G022082P03LogDown = N3.frac (865755231573) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G022082P03LogUp = N3.frac (432877615787) (549755813888) := rfl
  have hBridge6 : q11EdgeS002G022082P03LogY = N3.frac (-233756396203) (1965266859349) := rfl
  have hBridge7 : q11EdgeS002G022082P03LogH0 = N3.frac (272011087331544602708093658926211188273844978536447449989861240287055351519792408503543979142495032477150321630266802552292388) (270723440135150555642214323086035911390415308605353237560347045530922961702574246404015545315278156185445844598733374494485315) := rfl
  have hBridge8 : q11EdgeS002G022082P03LogP6 = N3.frac (26617179785702419561540576248356872016265672021080010537736204506495986991697477592068919047892264848583584076655645026660465271391188241) (3319390658995004660678810556507305042534818555569898990388983574938747573143451536900227685800516078648033576858119096816354313724779533756348822801) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (865755231573 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 865755231572 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G022082P03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1965266859349 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1965266859348 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-233756396203 : Int) * 1 < (0 : Int) * 1965266859349 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 233756396202 rfl
  have hBridge16 : q11EdgeS002G022082P03LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G022082P03LogY) = N3.frac (233756396203) (1965266859349) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-233756396203) (1965266859349))
  have hInt18 : (1965266859349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (270723440135150555642214323086035911390415308605353237560347045530922961702574246404015545315278156185445844598733374494485315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (532043804946564348586246814455237781096470349323613170468972341029048075206487495078910087723930292032914653037875454036205815530250959935 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-233756396203 : Int) * (272011087331544602708093658926211188273844978536447449989861240287055351519792408503543979142495032477150321630266802552292388 : Int) * (532043804946564348586246814455237781096470349323613170468972341029048075206487495078910087723930292032914653037875454036205815530250959935 : Int) = (-63584331501881374170599368090787370067792334464967841195919032417533896202052032438466052718068237005688103127393527574011631075229002764 : Int) * 1965266859349 * 270723440135150555642214323086035911390415308605353237560347045530922961702574246404015545315278156185445844598733374494485315 := rfl
  have hBridge22 : (q11EdgeS002G022082P03LogY * q11EdgeS002G022082P03LogH0) = N3.frac (-63584331501881374170599368090787370067792334464967841195919032417533896202052032438466052718068237005688103127393527574011631075229002764) (532043804946564348586246814455237781096470349323613170468972341029048075206487495078910087723930292032914653037875454036205815530250959935) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (532043804946564348586246814455237781096470349323613170468972341029048075206487495078910087723930292032914653037875454036205815530250959935 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (532043804946564348586246814455237781096470349323613170468972341029048075206487495078910087723930292032914653037875454036205815530250959935 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-63584331501881374170599368090787370067792334464967841195919032417533896202052032438466052718068237005688103127393527574011631075229002764 : Int) * (532043804946564348586246814455237781096470349323613170468972341029048075206487495078910087723930292032914653037875454036205815530250959935 : Int) = (-127168663003762748341198736181574740135584668929935682391838064835067792404104064876932105436136474011376206254787055148023262150458005528 : Int) * 1 * 532043804946564348586246814455237781096470349323613170468972341029048075206487495078910087723930292032914653037875454036205815530250959935 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G022082P03LogY * q11EdgeS002G022082P03LogH0)) = N3.frac (-127168663003762748341198736181574740135584668929935682391838064835067792404104064876932105436136474011376206254787055148023262150458005528) (532043804946564348586246814455237781096470349323613170468972341029048075206487495078910087723930292032914653037875454036205815530250959935) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1965266859349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (3319390658995004660678810556507305042534818555569898990388983574938747573143451536900227685800516078648033576858119096816354313724779533756348822801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6523488455355520246171863456820058275718313720684424019682923686168218828119126661369697646836198596807998025566654524371677106753905720262772179575434591216549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (233756396203 : Int) * (26617179785702419561540576248356872016265672021080010537736204506495986991697477592068919047892264848583584076655645026660465271391188241 : Int) * (6523488455355520246171863456820058275718313720684424019682923686168218828119126661369697646836198596807998025566654524371677106753905720262772179575434591216549 : Int) = (6221936023793137421683216482571840302771961889467630711222479303317910022460769643527376651441037794004514082784478882048570217935640519466150648923 : Int) * 1965266859349 * 3319390658995004660678810556507305042534818555569898990388983574938747573143451536900227685800516078648033576858119096816354313724779533756348822801 := rfl
  have hBridge32 : ((-q11EdgeS002G022082P03LogY) * q11EdgeS002G022082P03LogP6) = N3.frac (6221936023793137421683216482571840302771961889467630711222479303317910022460769643527376651441037794004514082784478882048570217935640519466150648923) (6523488455355520246171863456820058275718313720684424019682923686168218828119126661369697646836198596807998025566654524371677106753905720262772179575434591216549) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1965266859349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1965266859349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3862273828455482148703801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-233756396203 : Int) * (-233756396203 : Int) * (3862273828455482148703801 : Int) = (54642052765813912817209 : Int) * 1965266859349 * 1965266859349 := rfl
  have hBridge37 : (q11EdgeS002G022082P03LogY * q11EdgeS002G022082P03LogY) = N3.frac (54642052765813912817209) (3862273828455482148703801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G022082P03LogY ^ 2) = (q11EdgeS002G022082P03LogY * q11EdgeS002G022082P03LogY) := pow_two q11EdgeS002G022082P03LogY
  have hBridge39 : (q11EdgeS002G022082P03LogY ^ 2) = N3.frac (54642052765813912817209) (3862273828455482148703801) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3862273828455482148703801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3862273828455482148703801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3862273828455482148703801 - (54642052765813912817209 : Int) * 1) * (3862273828455482148703801 : Int) = (3807631775689668235886592 : Int) * 1 * 3862273828455482148703801 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G022082P03LogY ^ 2)) = N3.frac (3807631775689668235886592) (3862273828455482148703801) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (6523488455355520246171863456820058275718313720684424019682923686168218828119126661369697646836198596807998025566654524371677106753905720262772179575434591216549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3862273828455482148703801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (6431196500867854930574783439463106841983837794112877812863118464590319917119238945835064967491389444415283819158172931495632013504450140352728538644518805700608 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3807631775689668235886592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (6221936023793137421683216482571840302771961889467630711222479303317910022460769643527376651441037794004514082784478882048570217935640519466150648923 : Int) * 3862273828455482148703801 * (6431196500867854930574783439463106841983837794112877812863118464590319917119238945835064967491389444415283819158172931495632013504450140352728538644518805700608 : Int) = (6221936023793137421683216482571840302771961889467630711222479303317910022460769643527376651441037794004514082784478882048570217935640519466150648923 : Int) * 6523488455355520246171863456820058275718313720684424019682923686168218828119126661369697646836198596807998025566654524371677106753905720262772179575434591216549 * (3807631775689668235886592 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G022082P03LogY) * q11EdgeS002G022082P03LogP6) / ((1 : Rat) - (q11EdgeS002G022082P03LogY ^ 2))) = N3.frac (6221936023793137421683216482571840302771961889467630711222479303317910022460769643527376651441037794004514082784478882048570217935640519466150648923) (6431196500867854930574783439463106841983837794112877812863118464590319917119238945835064967491389444415283819158172931495632013504450140352728538644518805700608) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (6431196500867854930574783439463106841983837794112877812863118464590319917119238945835064967491389444415283819158172931495632013504450140352728538644518805700608 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (3215598250433927465287391719731553420991918897056438906431559232295159958559619472917532483745694722207641909579086465747816006752225070176364269322259402850304 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (6221936023793137421683216482571840302771961889467630711222479303317910022460769643527376651441037794004514082784478882048570217935640519466150648923 : Int) * (3215598250433927465287391719731553420991918897056438906431559232295159958559619472917532483745694722207641909579086465747816006752225070176364269322259402850304 : Int) = (6221936023793137421683216482571840302771961889467630711222479303317910022460769643527376651441037794004514082784478882048570217935640519466150648923 : Int) * 1 * 6431196500867854930574783439463106841983837794112877812863118464590319917119238945835064967491389444415283819158172931495632013504450140352728538644518805700608 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G022082P03LogY) * q11EdgeS002G022082P03LogP6) / ((1 : Rat) - (q11EdgeS002G022082P03LogY ^ 2)))) = N3.frac (6221936023793137421683216482571840302771961889467630711222479303317910022460769643527376651441037794004514082784478882048570217935640519466150648923) (3215598250433927465287391719731553420991918897056438906431559232295159958559619472917532483745694722207641909579086465747816006752225070176364269322259402850304) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS002G022082P03LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS002G022082P03LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS002G022082P03LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G022082P03LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((432877615787 : Int) * 1099511627776 - (865755231573 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS002G022082P03LogUp - q11EdgeS002G022082P03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (865755231573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (865755231573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (865755231573 : Int) = (1 : Int) * 1099511627776 * (865755231573 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G022082P03LogUp - q11EdgeS002G022082P03LogDown) / q11EdgeS002G022082P03LogDown) = N3.frac (1) (865755231573) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (532043804946564348586246814455237781096470349323613170468972341029048075206487495078910087723930292032914653037875454036205815530250959935 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (3215598250433927465287391719731553420991918897056438906431559232295159958559619472917532483745694722207641909579086465747816006752225070176364269322259402850304 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (337637816295562383855176130571813109204151484190926085175313719390991795648760044656340910793297945831802400505804078903520680708983632368518248278837237299281920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-127168663003762748341198736181574740135584668929935682391838064835067792404104064876932105436136474011376206254787055148023262150458005528 : Int) * 3215598250433927465287391719731553420991918897056438906431559232295159958559619472917532483745694722207641909579086465747816006752225070176364269322259402850304 - (6221936023793137421683216482571840302771961889467630711222479303317910022460769643527376651441037794004514082784478882048570217935640519466150648923 : Int) * 532043804946564348586246814455237781096470349323613170468972341029048075206487495078910087723930292032914653037875454036205815530250959935) * (337637816295562383855176130571813109204151484190926085175313719390991795648760044656340910793297945831802400505804078903520680708983632368518248278837237299281920 : Int) = (-80701907021502998719021349721253718200922935578301956715348597867202249283636970869525952572474067905154790783048014627978987529926393938813803812979757004317011 : Int) * 532043804946564348586246814455237781096470349323613170468972341029048075206487495078910087723930292032914653037875454036205815530250959935 * 3215598250433927465287391719731553420991918897056438906431559232295159958559619472917532483745694722207641909579086465747816006752225070176364269322259402850304 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G022082P03LogY * q11EdgeS002G022082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS002G022082P03LogY) * q11EdgeS002G022082P03LogP6) / ((1 : Rat) - (q11EdgeS002G022082P03LogY ^ 2))))) = N3.frac (-80701907021502998719021349721253718200922935578301956715348597867202249283636970869525952572474067905154790783048014627978987529926393938813803812979757004317011) (337637816295562383855176130571813109204151484190926085175313719390991795648760044656340910793297945831802400505804078903520680708983632368518248278837237299281920) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G022082P03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (337637816295562383855176130571813109204151484190926085175313719390991795648760044656340910793297945831802400505804078903520680708983632368518248278837237299281920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (32199651364856947312848675782376585884490154666035278813868877352809123577953342881807414130525393088512649584370048418380802222154963719226670101054881792000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-80701907021502998719021349721253718200922935578301956715348597867202249283636970869525952572474067905154790783048014627978987529926393938813803812979757004317011 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 337637816295562383855176130571813109204151484190926085175313719390991795648760044656340910793297945831802400505804078903520680708983632368518248278837237299281920) * (32199651364856947312848675782376585884490154666035278813868877352809123577953342881807414130525393088512649584370048418380802222154963719226670101054881792000000000000000000000 : Int) = (36941861515986313827568258705205899959849331348918806573154850377053011552751507536412653466463193669456101616852524604894481736404758095405301213208109533907683926680272698653 : Int) * 337637816295562383855176130571813109204151484190926085175313719390991795648760044656340910793297945831802400505804078903520680708983632368518248278837237299281920 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G022082P03LogY * q11EdgeS002G022082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS002G022082P03LogY) * q11EdgeS002G022082P03LogP6) / ((1 : Rat) - (q11EdgeS002G022082P03LogY ^ 2))))) + ((q11EdgeS002G022082P03LogK : Rat) * L2.lo)) = N3.frac (36941861515986313827568258705205899959849331348918806573154850377053011552751507536412653466463193669456101616852524604894481736404758095405301213208109533907683926680272698653) (32199651364856947312848675782376585884490154666035278813868877352809123577953342881807414130525393088512649584370048418380802222154963719226670101054881792000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (532043804946564348586246814455237781096470349323613170468972341029048075206487495078910087723930292032914653037875454036205815530250959935 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3215598250433927465287391719731553420991918897056438906431559232295159958559619472917532483745694722207641909579086465747816006752225070176364269322259402850304 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (337637816295562383855176130571813109204151484190926085175313719390991795648760044656340910793297945831802400505804078903520680708983632368518248278837237299281920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-127168663003762748341198736181574740135584668929935682391838064835067792404104064876932105436136474011376206254787055148023262150458005528 : Int) * 3215598250433927465287391719731553420991918897056438906431559232295159958559619472917532483745694722207641909579086465747816006752225070176364269322259402850304 + (6221936023793137421683216482571840302771961889467630711222479303317910022460769643527376651441037794004514082784478882048570217935640519466150648923 : Int) * 532043804946564348586246814455237781096470349323613170468972341029048075206487495078910087723930292032914653037875454036205815530250959935) * (337637816295562383855176130571813109204151484190926085175313719390991795648760044656340910793297945831802400505804078903520680708983632368518248278837237299281920 : Int) = (-80701907020196392154024790862700242739582849114719844718560395417845528629940209764809190947333318808352172846307066670594246964696194193047319303891865368043181 : Int) * 532043804946564348586246814455237781096470349323613170468972341029048075206487495078910087723930292032914653037875454036205815530250959935 * 3215598250433927465287391719731553420991918897056438906431559232295159958559619472917532483745694722207641909579086465747816006752225070176364269322259402850304 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G022082P03LogY * q11EdgeS002G022082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS002G022082P03LogY) * q11EdgeS002G022082P03LogP6) / ((1 : Rat) - (q11EdgeS002G022082P03LogY ^ 2))))) = N3.frac (-80701907020196392154024790862700242739582849114719844718560395417845528629940209764809190947333318808352172846307066670594246964696194193047319303891865368043181) (337637816295562383855176130571813109204151484190926085175313719390991795648760044656340910793297945831802400505804078903520680708983632368518248278837237299281920) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (337637816295562383855176130571813109204151484190926085175313719390991795648760044656340910793297945831802400505804078903520680708983632368518248278837237299281920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (865755231573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (337637816295562383855176130571813109204151484190926085175313719390991795648760044656340910793297945831802400505804078903520680708983632368518248278837237299281920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-80701907020196392154024790862700242739582849114719844718560395417845528629940209764809190947333318808352172846307066670594246964696194193047319303891865368043181 : Int) * 865755231573 + (1 : Int) * 337637816295562383855176130571813109204151484190926085175313719390991795648760044656340910793297945831802400505804078903520680708983632368518248278837237299281920) * (337637816295562383855176130571813109204151484190926085175313719390991795648760044656340910793297945831802400505804078903520680708983632368518248278837237299281920 : Int) = (-80701907019806399920674835124291713860057400355131501734645111912741467328615696404762494458646917994937982479439423314373342495464125042732236761539919761940141 : Int) * 337637816295562383855176130571813109204151484190926085175313719390991795648760044656340910793297945831802400505804078903520680708983632368518248278837237299281920 * 865755231573 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G022082P03LogY * q11EdgeS002G022082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS002G022082P03LogY) * q11EdgeS002G022082P03LogP6) / ((1 : Rat) - (q11EdgeS002G022082P03LogY ^ 2))))) + ((q11EdgeS002G022082P03LogUp - q11EdgeS002G022082P03LogDown) / q11EdgeS002G022082P03LogDown)) = N3.frac (-80701907019806399920674835124291713860057400355131501734645111912741467328615696404762494458646917994937982479439423314373342495464125042732236761539919761940141) (337637816295562383855176130571813109204151484190926085175313719390991795648760044656340910793297945831802400505804078903520680708983632368518248278837237299281920) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G022082P03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (337637816295562383855176130571813109204151484190926085175313719390991795648760044656340910793297945831802400505804078903520680708983632368518248278837237299281920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (32199651364856947312848675782376585884490154666035278813868877352809123577953342881807414130525393088512649584370048418380802222154963719226670101054881792000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-80701907019806399920674835124291713860057400355131501734645111912741467328615696404762494458646917994937982479439423314373342495464125042732236761539919761940141 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 337637816295562383855176130571813109204151484190926085175313719390991795648760044656340910793297945831802400505804078903520680708983632368518248278837237299281920) * (32199651364856947312848675782376585884490154666035278813868877352809123577953342881807414130525393088512649584370048418380802222154963719226670101054881792000000000000000000000 : Int) = (36941861516148114097555535758042616526753007142024321213878249436619760565257220227104166690599991574379492017280837593678246559886687593494958845354735482538389426001034805987 : Int) * 337637816295562383855176130571813109204151484190926085175313719390991795648760044656340910793297945831802400505804078903520680708983632368518248278837237299281920 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G022082P03LogY * q11EdgeS002G022082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS002G022082P03LogY) * q11EdgeS002G022082P03LogP6) / ((1 : Rat) - (q11EdgeS002G022082P03LogY ^ 2))))) + ((q11EdgeS002G022082P03LogUp - q11EdgeS002G022082P03LogDown) / q11EdgeS002G022082P03LogDown)) + ((q11EdgeS002G022082P03LogK : Rat) * L2.hi)) = N3.frac (36941861516148114097555535758042616526753007142024321213878249436619760565257220227104166690599991574379492017280837593678246559886687593494958845354735482538389426001034805987) (32199651364856947312848675782376585884490154666035278813868877352809123577953342881807414130525393088512649584370048418380802222154963719226670101054881792000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (32199651364856947312848675782376585884490154666035278813868877352809123577953342881807414130525393088512649584370048418380802222154963719226670101054881792000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1261442424586 : Int) * 32199651364856947312848675782376585884490154666035278813868877352809123577953342881807414130525393088512649584370048418380802222154963719226670101054881792000000000000000000000 ≤ (36941861515986313827568258705205899959849331348918806573154850377053011552751507536412653466463193669456101616852524604894481736404758095405301213208109533907683926680272698653 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8631231321262063270280202644827320785219622129503110769877905973579122588059293833406165481093185082025755742129187363404491674441366204212420718437682226338070803532352585728 rfl
  have hInt115 : (36941861515986313827568258705205899959849331348918806573154850377053011552751507536412653466463193669456101616852524604894481736404758095405301213208109533907683926680272698653 : Int) * 1099511627776 < ((1261442424586 : Int)+1) * 32199651364856947312848675782376585884490154666035278813868877352809123577953342881807414130525393088512649584370048418380802222154963719226670101054881792000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23568420043594884042568473137549265099270532536532168043990971379230000989894049048401248649432208006486893842240861054976310547713597515014249382617199565661929196467647414271 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G022082P03LogY * q11EdgeS002G022082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS002G022082P03LogY) * q11EdgeS002G022082P03LogP6) / ((1 : Rat) - (q11EdgeS002G022082P03LogY ^ 2))))) + ((q11EdgeS002G022082P03LogK : Rat) * L2.lo))) = N3.frac (1261442424586) 1099511627776 := root129_rdn_cert (1261442424586 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (32199651364856947312848675782376585884490154666035278813868877352809123577953342881807414130525393088512649584370048418380802222154963719226670101054881792000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1261442424592 : Int)-1) * 32199651364856947312848675782376585884490154666035278813868877352809123577953342881807414130525393088512649584370048418380802222154963719226670101054881792000000000000000000000 < (36941861516148114097555535758042616526753007142024321213878249436619760565257220227104166690599991574379492017280837593678246559886687593494958845354735482538389426001034805987 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25534252725284597880427014548351370837981049543311034856397311274130245739499087563649691771129683391129369715519836819686091129496693120157592098310435119784077791198720294911 rfl
  have hInt119 : (36941861516148114097555535758042616526753007142024321213878249436619760565257220227104166690599991574379492017280837593678246559886687593494958845354735482538389426001034805987 : Int) * 1099511627776 ≤ (1261442424592 : Int) * 32199651364856947312848675782376585884490154666035278813868877352809123577953342881807414130525393088512649584370048418380802222154963719226670101054881792000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6665398639572349432421661234025215046509105122724243957471566078678877838454255318157722359395709697383279868850211598694711092658270599069078002744446672215922208801279705088 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G022082P03LogY * q11EdgeS002G022082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS002G022082P03LogY) * q11EdgeS002G022082P03LogP6) / ((1 : Rat) - (q11EdgeS002G022082P03LogY ^ 2))))) + ((q11EdgeS002G022082P03LogUp - q11EdgeS002G022082P03LogDown) / q11EdgeS002G022082P03LogDown)) + ((q11EdgeS002G022082P03LogK : Rat) * L2.hi))) = N3.frac (1261442424592) 1099511627776 := root129_rup_cert (1261442424592 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G022082P03LogPositive.lo = N3.frac (630721212293) (549755813888) := rfl
  have hBridge122 : q11EdgeS002G022082P03LogPositive.hi = N3.frac (78840151537) (68719476736) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1261442424586 : Int) * 549755813888 = (630721212293 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G022082P03LogY * q11EdgeS002G022082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS002G022082P03LogY) * q11EdgeS002G022082P03LogP6) / ((1 : Rat) - (q11EdgeS002G022082P03LogY ^ 2))))) + ((q11EdgeS002G022082P03LogK : Rat) * L2.lo))) = q11EdgeS002G022082P03LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1261442424592 : Int) * 68719476736 = (78840151537 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G022082P03LogY * q11EdgeS002G022082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS002G022082P03LogY) * q11EdgeS002G022082P03LogP6) / ((1 : Rat) - (q11EdgeS002G022082P03LogY ^ 2))))) + ((q11EdgeS002G022082P03LogUp - q11EdgeS002G022082P03LogDown) / q11EdgeS002G022082P03LogDown)) + ((q11EdgeS002G022082P03LogK : Rat) * L2.hi))) = q11EdgeS002G022082P03LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G022082P03LogValue : QI := ⟨((630721212293 : Rat) / 549755813888), ((78840151537 : Rat) / 68719476736)⟩
theorem q11EdgeS002G022082P03LogValue_exact : logI q11EdgeS002G022082P03LogArgument = q11EdgeS002G022082P03LogValue := by
  refine q11LogI082_exact q11EdgeS002G022082P03LogArgument q11EdgeS002G022082P03LogK q11EdgeS002G022082P03LogPositive q11EdgeS002G022082P03LogValue q11EdgeS002G022082P03LogK_exact q11EdgeS002G022082P03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G022082P03LogArgument = N3.frac (4982521914341578014394158619963231755312081) (1581954281266434338549763831317328001562500) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1581954281266434338549763831317328001562500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1581954281266434338549763831317328001562499 rfl
  have hInt7 : (0 : Int) * 1581954281266434338549763831317328001562500 < (4982521914341578014394158619963231755312081 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4982521914341578014394158619963231755312080 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G022082P03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G022082P03LogPositive.lo = N3.frac (630721212293) (549755813888) := rfl
  have hBridge10 : q11EdgeS002G022082P03LogPositive.hi = N3.frac (78840151537) (68719476736) := rfl
  have hBridge11 : q11EdgeS002G022082P03LogValue.lo = N3.frac (630721212293) (549755813888) := rfl
  have hBridge12 : q11EdgeS002G022082P03LogValue.hi = N3.frac (78840151537) (68719476736) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (630721212293 : Int) * 549755813888 = (630721212293 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS002G022082P03LogPositive.lo = q11EdgeS002G022082P03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (78840151537 : Int) * 68719476736 = (78840151537 : Int) * 68719476736 := rfl
  have hBridge20 : q11EdgeS002G022082P03LogPositive.hi = q11EdgeS002G022082P03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G022082P03AtanMagnitude : Rat := ((740245425794409271997 : Rat) / 75168182287500000000)
def q11EdgeS002G022082P03AtanReduced : Rat := ((75168182287500000000 : Rat) / 740245425794409271997)
def q11EdgeS002G022082P03AtanRatio : Rat := ((75168182287500000000 : Rat) / 740245425794409271997)
def q11EdgeS002G022082P03AtanDown : Rat := ((111649849609 : Rat) / 1099511627776)
def q11EdgeS002G022082P03AtanUp : Rat := ((55824924805 : Rat) / 549755813888)
def q11EdgeS002G022082P03AtanIndex : Nat := 0
theorem q11EdgeS002G022082P03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G022082P03AtanArgument = q11EdgeS002G022082P03AtanMagnitude := by
  have hBridge1 : q11EdgeS002G022082P03AtanArgument = N3.frac (740245425794409271997) (75168182287500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (75168182287500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 75168182287499999999 rfl
  have hInt5 : (0 : Int) * 75168182287500000000 ≤ (740245425794409271997 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 740245425794409271997 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G022082P03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G022082P03AtanMagnitude = N3.frac (740245425794409271997) (75168182287500000000) := rfl
  have hInt8 : (75168182287500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (75168182287500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (740245425794409271997 : Int) * 75168182287500000000 = (740245425794409271997 : Int) * 75168182287500000000 := rfl
  have hBridge11 : q11EdgeS002G022082P03AtanArgument = q11EdgeS002G022082P03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G022082P03AtanReduced_exact : q11AtanPArg082 q11EdgeS002G022082P03AtanMagnitude = q11EdgeS002G022082P03AtanReduced := by
  have hBridge1 : q11EdgeS002G022082P03AtanMagnitude = N3.frac (740245425794409271997) (75168182287500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (75168182287500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 75168182287499999999 rfl
  have hInt5 : (1 : Int) * 75168182287500000000 < (740245425794409271997 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 665077243506909271996 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G022082P03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (75168182287500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (740245425794409271997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (740245425794409271997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 75168182287500000000 * (740245425794409271997 : Int) = (75168182287500000000 : Int) * 1 * (740245425794409271997 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G022082P03AtanMagnitude) = N3.frac (75168182287500000000) (740245425794409271997) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G022082P03AtanReduced = N3.frac (75168182287500000000) (740245425794409271997) := rfl
  have hInt14 : (740245425794409271997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (740245425794409271997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (75168182287500000000 : Int) * 740245425794409271997 = (75168182287500000000 : Int) * 740245425794409271997 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G022082P03AtanMagnitude) = q11EdgeS002G022082P03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G022082P03AtanIndex_exact : atIdx q11EdgeS002G022082P03AtanReduced = q11EdgeS002G022082P03AtanIndex := by
  have hBridge1 : q11EdgeS002G022082P03AtanReduced = N3.frac (75168182287500000000) (740245425794409271997) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (740245425794409271997 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 740245425794409271996 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (75168182287500000000 : Int) * 8 < (1 : Int) * 740245425794409271997 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 138899967494409271996 rfl
  have hBridge13 : q11EdgeS002G022082P03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G022082P03AtanIndex]
theorem q11EdgeS002G022082P03AtanRatio_exact : (q11EdgeS002G022082P03AtanReduced - (q11EdgeS002G022082P03AtanIndex : Rat) / 4) / (1 + q11EdgeS002G022082P03AtanReduced * ((q11EdgeS002G022082P03AtanIndex : Rat) / 4)) = q11EdgeS002G022082P03AtanRatio := by
  have hBridge1 : q11EdgeS002G022082P03AtanReduced = N3.frac (75168182287500000000) (740245425794409271997) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G022082P03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G022082P03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G022082P03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G022082P03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (740245425794409271997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (740245425794409271997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((75168182287500000000 : Int) * 1 - (0 : Int) * 740245425794409271997) * (740245425794409271997 : Int) = (75168182287500000000 : Int) * 740245425794409271997 * 1 := rfl
  have hBridge16 : (q11EdgeS002G022082P03AtanReduced - ((q11EdgeS002G022082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (75168182287500000000) (740245425794409271997) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (740245425794409271997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (75168182287500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 740245425794409271997 * 1 := rfl
  have hBridge22 : (q11EdgeS002G022082P03AtanReduced * ((q11EdgeS002G022082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G022082P03AtanReduced * ((q11EdgeS002G022082P03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (740245425794409271997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (740245425794409271997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (75168182287500000000 : Int) * 1 * (740245425794409271997 : Int) = (75168182287500000000 : Int) * 740245425794409271997 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G022082P03AtanReduced - ((q11EdgeS002G022082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G022082P03AtanReduced * ((q11EdgeS002G022082P03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (75168182287500000000) (740245425794409271997) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G022082P03AtanRatio = N3.frac (75168182287500000000) (740245425794409271997) := rfl
  have hInt35 : (740245425794409271997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (740245425794409271997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (75168182287500000000 : Int) * 740245425794409271997 = (75168182287500000000 : Int) * 740245425794409271997 := rfl
  have hBridge38 : ((q11EdgeS002G022082P03AtanReduced - ((q11EdgeS002G022082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G022082P03AtanReduced * ((q11EdgeS002G022082P03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G022082P03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G022082P03AtanDown_exact : rdn q11EdgeS002G022082P03AtanRatio = q11EdgeS002G022082P03AtanDown := by
  have hBridge1 : q11EdgeS002G022082P03AtanRatio = N3.frac (75168182287500000000) (740245425794409271997) := rfl
  have hInt2 : 0 < (740245425794409271997 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (111649849609 : Int) * 740245425794409271997 ≤ (75168182287500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 196251646139774900827 rfl
  have hInt4 : (75168182287500000000 : Int) * 1099511627776 < ((111649849609 : Int)+1) * 740245425794409271997 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 543993779654634371169 rfl
  have hBridge5 : (rdn q11EdgeS002G022082P03AtanRatio) = N3.frac (111649849609) 1099511627776 := root129_rdn_cert (111649849609 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G022082P03AtanDown = N3.frac (111649849609) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (111649849609 : Int) * 1099511627776 = (111649849609 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G022082P03AtanRatio) = q11EdgeS002G022082P03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G022082P03AtanUp_exact : rup q11EdgeS002G022082P03AtanRatio = q11EdgeS002G022082P03AtanUp := by
  have hBridge1 : q11EdgeS002G022082P03AtanRatio = N3.frac (75168182287500000000) (740245425794409271997) := rfl
  have hInt2 : 0 < (740245425794409271997 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((111649849610 : Int)-1) * 740245425794409271997 < (75168182287500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 196251646139774900826 rfl
  have hInt4 : (75168182287500000000 : Int) * 1099511627776 ≤ (111649849610 : Int) * 740245425794409271997 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 543993779654634371170 rfl
  have hBridge5 : (rup q11EdgeS002G022082P03AtanRatio) = N3.frac (111649849610) 1099511627776 := root129_rup_cert (111649849610 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G022082P03AtanUp = N3.frac (55824924805) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (111649849610 : Int) * 549755813888 = (55824924805 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G022082P03AtanRatio) = q11EdgeS002G022082P03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G022082P03AtanH0 : Rat := ((8916931039750035919216012406663058995353866659217217678528573736612896958125883381859828259762574297660358618081456470480533 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS002G022082P03AtanH1 : Rat := ((2451913249469371732854732647088302504974482078567046798987104268214928825932495872016629602365469947 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS002G022082P03AtanH2 : Rat := ((1215478512202440014866110908317604657515808862397135253321163494603029605493 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS002G022082P03AtanH3 : Rat := ((143538054704194769013781116296210079841231322999455 : Rat) / (693 * 2 ^ 160))
def q11EdgeS002G022082P03AtanH4 : Rat := ((13185992815501510064692007 : Rat) / (99 * 2 ^ 80))
def q11EdgeS002G022082P03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G022082P03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G022082P03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G022082P03AtanP1 : Rat := ((12465688917712317452881 : Rat) / (1 * 2 ^ 80))
def q11EdgeS002G022082P03AtanP2 : Rat := ((155393400193175688445036098993432875655200161 : Rat) / (1 * 2 ^ 160))
def q11EdgeS002G022082P03AtanP3 : Rat := ((1937085786673705269503252262639052791441566434327275009685741113841 : Rat) / (1 * 2 ^ 240))
def q11EdgeS002G022082P03AtanP4 : Rat := ((24147108823596454086946591696865877853519697276990869957699360553383940714673000974425921 : Rat) / (1 * 2 ^ 320))
def q11EdgeS002G022082P03AtanP5 : Rat := ((301010346857099632843814029011582455902292045570281385126989505684865889336833182801157586684141060067942528401 : Rat) / (1 * 2 ^ 400))
def q11EdgeS002G022082P03AtanP6 : Rat := ((3752301344933287599469977267617345784815627840398142781659331733915246972754570826484718974126684820998718765866207474349895321773281 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS002G022082P03AtanH6_exact : hsum (-q11EdgeS002G022082P03AtanDown ^ 2) 6 0 = q11EdgeS002G022082P03AtanH6 := by
  have hBridge1 : q11EdgeS002G022082P03AtanDown = N3.frac (111649849609) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (111649849609 : Int) * (111649849609 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12465688917712317452881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G022082P03AtanDown * q11EdgeS002G022082P03AtanDown) = N3.frac (12465688917712317452881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G022082P03AtanDown ^ 2) = (q11EdgeS002G022082P03AtanDown * q11EdgeS002G022082P03AtanDown) := pow_two q11EdgeS002G022082P03AtanDown
  have hBridge8 : (q11EdgeS002G022082P03AtanDown ^ 2) = N3.frac (12465688917712317452881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G022082P03AtanDown ^ 2)) = N3.frac (-12465688917712317452881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12465688917712317452881) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G022082P03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G022082P03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G022082P03AtanH5_exact : hsum (-q11EdgeS002G022082P03AtanDown ^ 2) 5 1 = q11EdgeS002G022082P03AtanH5 := by
  have hBridge1 : q11EdgeS002G022082P03AtanDown = N3.frac (111649849609) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (111649849609 : Int) * (111649849609 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12465688917712317452881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G022082P03AtanDown * q11EdgeS002G022082P03AtanDown) = N3.frac (12465688917712317452881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G022082P03AtanDown ^ 2) = (q11EdgeS002G022082P03AtanDown * q11EdgeS002G022082P03AtanDown) := pow_two q11EdgeS002G022082P03AtanDown
  have hBridge8 : (q11EdgeS002G022082P03AtanDown ^ 2) = N3.frac (12465688917712317452881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G022082P03AtanDown ^ 2)) = N3.frac (-12465688917712317452881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12465688917712317452881) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G022082P03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G022082P03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-12465688917712317452881 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G022082P03AtanDown ^ 2)) * q11EdgeS002G022082P03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G022082P03AtanDown ^ 2)) * q11EdgeS002G022082P03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G022082P03AtanDown ^ 2)) * q11EdgeS002G022082P03AtanH6)) = q11EdgeS002G022082P03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G022082P03AtanDown ^ 2) 5 0 q11EdgeS002G022082P03AtanH6 q11EdgeS002G022082P03AtanH5 q11EdgeS002G022082P03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_0a0e8b721675f8c2 : q11EdgeS002G022082P03AtanH4 = N3.frac (13185992815501510064692007) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G022082P03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G022082P03AtanH4_exact : hsum (-q11EdgeS002G022082P03AtanDown ^ 2) 4 2 = q11EdgeS002G022082P03AtanH4 := by
  have hBridge1 : q11EdgeS002G022082P03AtanDown = N3.frac (111649849609) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (111649849609 : Int) * (111649849609 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12465688917712317452881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G022082P03AtanDown * q11EdgeS002G022082P03AtanDown) = N3.frac (12465688917712317452881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G022082P03AtanDown ^ 2) = (q11EdgeS002G022082P03AtanDown * q11EdgeS002G022082P03AtanDown) := pow_two q11EdgeS002G022082P03AtanDown
  have hBridge8 : (q11EdgeS002G022082P03AtanDown ^ 2) = N3.frac (12465688917712317452881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G022082P03AtanDown ^ 2)) = N3.frac (-12465688917712317452881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12465688917712317452881) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G022082P03AtanH4 = N3.frac (13185992815501510064692007) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_0a0e8b721675f8c2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G022082P03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-12465688917712317452881 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-12465688917712317452881 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G022082P03AtanDown ^ 2)) * q11EdgeS002G022082P03AtanH5) = N3.frac (-12465688917712317452881) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-12465688917712317452881 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13185992815501510064692007 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G022082P03AtanDown ^ 2)) * q11EdgeS002G022082P03AtanH5)) = N3.frac (13185992815501510064692007) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13185992815501510064692007 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13185992815501510064692007 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G022082P03AtanDown ^ 2)) * q11EdgeS002G022082P03AtanH5)) = q11EdgeS002G022082P03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G022082P03AtanDown ^ 2) 4 1 q11EdgeS002G022082P03AtanH5 q11EdgeS002G022082P03AtanH4 q11EdgeS002G022082P03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_d2dddd87ec433d6b : q11EdgeS002G022082P03AtanH3 = N3.frac (143538054704194769013781116296210079841231322999455) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G022082P03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G022082P03AtanH3_exact : hsum (-q11EdgeS002G022082P03AtanDown ^ 2) 3 3 = q11EdgeS002G022082P03AtanH3 := by
  have hBridge1 : q11EdgeS002G022082P03AtanDown = N3.frac (111649849609) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (111649849609 : Int) * (111649849609 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12465688917712317452881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G022082P03AtanDown * q11EdgeS002G022082P03AtanDown) = N3.frac (12465688917712317452881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G022082P03AtanDown ^ 2) = (q11EdgeS002G022082P03AtanDown * q11EdgeS002G022082P03AtanDown) := pow_two q11EdgeS002G022082P03AtanDown
  have hBridge8 : (q11EdgeS002G022082P03AtanDown ^ 2) = N3.frac (12465688917712317452881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G022082P03AtanDown ^ 2)) = N3.frac (-12465688917712317452881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12465688917712317452881) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G022082P03AtanH3 = N3.frac (143538054704194769013781116296210079841231322999455) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_d2dddd87ec433d6b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G022082P03AtanH4 = N3.frac (13185992815501510064692007) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_0a0e8b721675f8c2
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-12465688917712317452881 : Int) * (13185992815501510064692007 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-164372484509231412626240306100277014957999822167 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G022082P03AtanDown ^ 2)) * q11EdgeS002G022082P03AtanH4) = N3.frac (-164372484509231412626240306100277014957999822167) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-164372484509231412626240306100277014957999822167 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143538054704194769013781116296210079841231322999455 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G022082P03AtanDown ^ 2)) * q11EdgeS002G022082P03AtanH4)) = N3.frac (143538054704194769013781116296210079841231322999455) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143538054704194769013781116296210079841231322999455 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143538054704194769013781116296210079841231322999455 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G022082P03AtanDown ^ 2)) * q11EdgeS002G022082P03AtanH4)) = q11EdgeS002G022082P03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G022082P03AtanDown ^ 2) 3 2 q11EdgeS002G022082P03AtanH4 q11EdgeS002G022082P03AtanH3 q11EdgeS002G022082P03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_b6b46db8aafaf473 : q11EdgeS002G022082P03AtanH2 = N3.frac (1215478512202440014866110908317604657515808862397135253321163494603029605493) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G022082P03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G022082P03AtanH2_exact : hsum (-q11EdgeS002G022082P03AtanDown ^ 2) 2 4 = q11EdgeS002G022082P03AtanH2 := by
  have hBridge1 : q11EdgeS002G022082P03AtanDown = N3.frac (111649849609) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (111649849609 : Int) * (111649849609 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12465688917712317452881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G022082P03AtanDown * q11EdgeS002G022082P03AtanDown) = N3.frac (12465688917712317452881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G022082P03AtanDown ^ 2) = (q11EdgeS002G022082P03AtanDown * q11EdgeS002G022082P03AtanDown) := pow_two q11EdgeS002G022082P03AtanDown
  have hBridge8 : (q11EdgeS002G022082P03AtanDown ^ 2) = N3.frac (12465688917712317452881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G022082P03AtanDown ^ 2)) = N3.frac (-12465688917712317452881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12465688917712317452881) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G022082P03AtanH2 = N3.frac (1215478512202440014866110908317604657515808862397135253321163494603029605493) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_b6b46db8aafaf473
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G022082P03AtanH3 = N3.frac (143538054704194769013781116296210079841231322999455) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_d2dddd87ec433d6b
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-12465688917712317452881 : Int) * (143538054704194769013781116296210079841231322999455 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-1789300737796065107022851939447574790527495627533736931421920578551179855 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G022082P03AtanDown ^ 2)) * q11EdgeS002G022082P03AtanH3) = N3.frac (-1789300737796065107022851939447574790527495627533736931421920578551179855) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-1789300737796065107022851939447574790527495627533736931421920578551179855 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1215478512202440014866110908317604657515808862397135253321163494603029605493 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G022082P03AtanDown ^ 2)) * q11EdgeS002G022082P03AtanH3)) = N3.frac (1215478512202440014866110908317604657515808862397135253321163494603029605493) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1215478512202440014866110908317604657515808862397135253321163494603029605493 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1215478512202440014866110908317604657515808862397135253321163494603029605493 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G022082P03AtanDown ^ 2)) * q11EdgeS002G022082P03AtanH3)) = q11EdgeS002G022082P03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G022082P03AtanDown ^ 2) 2 3 q11EdgeS002G022082P03AtanH3 q11EdgeS002G022082P03AtanH2 q11EdgeS002G022082P03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_3ee96b736f9a53d5 : q11EdgeS002G022082P03AtanH1 = N3.frac (2451913249469371732854732647088302504974482078567046798987104268214928825932495872016629602365469947) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G022082P03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G022082P03AtanH1_exact : hsum (-q11EdgeS002G022082P03AtanDown ^ 2) 1 5 = q11EdgeS002G022082P03AtanH1 := by
  have hBridge1 : q11EdgeS002G022082P03AtanDown = N3.frac (111649849609) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (111649849609 : Int) * (111649849609 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12465688917712317452881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G022082P03AtanDown * q11EdgeS002G022082P03AtanDown) = N3.frac (12465688917712317452881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G022082P03AtanDown ^ 2) = (q11EdgeS002G022082P03AtanDown * q11EdgeS002G022082P03AtanDown) := pow_two q11EdgeS002G022082P03AtanDown
  have hBridge8 : (q11EdgeS002G022082P03AtanDown ^ 2) = N3.frac (12465688917712317452881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G022082P03AtanDown ^ 2)) = N3.frac (-12465688917712317452881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12465688917712317452881) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G022082P03AtanH1 = N3.frac (2451913249469371732854732647088302504974482078567046798987104268214928825932495872016629602365469947) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_3ee96b736f9a53d5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G022082P03AtanH2 = N3.frac (1215478512202440014866110908317604657515808862397135253321163494603029605493) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_b6b46db8aafaf473
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-12465688917712317452881 : Int) * (1215478512202440014866110908317604657515808862397135253321163494603029605493 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-15151777019279412311517423537530187391641644754887150301728788819734957344143963259891608046275333 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G022082P03AtanDown ^ 2)) * q11EdgeS002G022082P03AtanH2) = N3.frac (-15151777019279412311517423537530187391641644754887150301728788819734957344143963259891608046275333) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-15151777019279412311517423537530187391641644754887150301728788819734957344143963259891608046275333 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2451913249469371732854732647088302504974482078567046798987104268214928825932495872016629602365469947 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G022082P03AtanDown ^ 2)) * q11EdgeS002G022082P03AtanH2)) = N3.frac (2451913249469371732854732647088302504974482078567046798987104268214928825932495872016629602365469947) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2451913249469371732854732647088302504974482078567046798987104268214928825932495872016629602365469947 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2451913249469371732854732647088302504974482078567046798987104268214928825932495872016629602365469947 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G022082P03AtanDown ^ 2)) * q11EdgeS002G022082P03AtanH2)) = q11EdgeS002G022082P03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G022082P03AtanDown ^ 2) 1 4 q11EdgeS002G022082P03AtanH2 q11EdgeS002G022082P03AtanH1 q11EdgeS002G022082P03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_edc913c091433ee2 : q11EdgeS002G022082P03AtanH0 = N3.frac (8916931039750035919216012406663058995353866659217217678528573736612896958125883381859828259762574297660358618081456470480533) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G022082P03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G022082P03AtanH0_exact : hsum (-q11EdgeS002G022082P03AtanDown ^ 2) 0 6 = q11EdgeS002G022082P03AtanH0 := by
  have hBridge1 : q11EdgeS002G022082P03AtanDown = N3.frac (111649849609) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (111649849609 : Int) * (111649849609 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12465688917712317452881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G022082P03AtanDown * q11EdgeS002G022082P03AtanDown) = N3.frac (12465688917712317452881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G022082P03AtanDown ^ 2) = (q11EdgeS002G022082P03AtanDown * q11EdgeS002G022082P03AtanDown) := pow_two q11EdgeS002G022082P03AtanDown
  have hBridge8 : (q11EdgeS002G022082P03AtanDown ^ 2) = N3.frac (12465688917712317452881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G022082P03AtanDown ^ 2)) = N3.frac (-12465688917712317452881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12465688917712317452881) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G022082P03AtanH0 = N3.frac (8916931039750035919216012406663058995353866659217217678528573736612896958125883381859828259762574297660358618081456470480533) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_edc913c091433ee2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G022082P03AtanH1 = N3.frac (2451913249469371732854732647088302504974482078567046798987104268214928825932495872016629602365469947) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_3ee96b736f9a53d5
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-12465688917712317452881 : Int) * (2451913249469371732854732647088302504974482078567046798987104268214928825932495872016629602365469947 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-30564787821102343941747524327377149198563912936041793429660933800447052162471357531892889353103288265045872804113594067307 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G022082P03AtanDown ^ 2)) * q11EdgeS002G022082P03AtanH1) = N3.frac (-30564787821102343941747524327377149198563912936041793429660933800447052162471357531892889353103288265045872804113594067307) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-30564787821102343941747524327377149198563912936041793429660933800447052162471357531892889353103288265045872804113594067307 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8916931039750035919216012406663058995353866659217217678528573736612896958125883381859828259762574297660358618081456470480533 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G022082P03AtanDown ^ 2)) * q11EdgeS002G022082P03AtanH1)) = N3.frac (8916931039750035919216012406663058995353866659217217678528573736612896958125883381859828259762574297660358618081456470480533) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8916931039750035919216012406663058995353866659217217678528573736612896958125883381859828259762574297660358618081456470480533 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8916931039750035919216012406663058995353866659217217678528573736612896958125883381859828259762574297660358618081456470480533 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G022082P03AtanDown ^ 2)) * q11EdgeS002G022082P03AtanH1)) = q11EdgeS002G022082P03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G022082P03AtanDown ^ 2) 0 5 q11EdgeS002G022082P03AtanH1 q11EdgeS002G022082P03AtanH0 q11EdgeS002G022082P03AtanH1_exact hBridge33
theorem q11EdgeS002G022082P03AtanP0_exact : (q11EdgeS002G022082P03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G022082P03AtanP0 := by
  have hBridge1 : q11EdgeS002G022082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G022082P03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_87f631898020d7cd : q11EdgeS002G022082P03AtanP1 = N3.frac (12465688917712317452881) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G022082P03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G022082P03AtanP1_exact : (q11EdgeS002G022082P03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G022082P03AtanP1 := by
  have hBridge1 : q11EdgeS002G022082P03AtanP1 = N3.frac (12465688917712317452881) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_87f631898020d7cd
  have hBridge2 : q11EdgeS002G022082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G022082P03AtanDown = N3.frac (111649849609) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (111649849609 : Int) * (111649849609 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12465688917712317452881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G022082P03AtanDown * q11EdgeS002G022082P03AtanDown) = N3.frac (12465688917712317452881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G022082P03AtanDown ^ 2) = (q11EdgeS002G022082P03AtanDown * q11EdgeS002G022082P03AtanDown) := pow_two q11EdgeS002G022082P03AtanDown
  have hBridge10 : (q11EdgeS002G022082P03AtanDown ^ 2) = N3.frac (12465688917712317452881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (12465688917712317452881 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12465688917712317452881 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G022082P03AtanP0 * (q11EdgeS002G022082P03AtanDown ^ 2)) = N3.frac (12465688917712317452881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (12465688917712317452881 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (12465688917712317452881 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G022082P03AtanP0 * (q11EdgeS002G022082P03AtanDown ^ 2)) = q11EdgeS002G022082P03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G022082P03AtanDown ^ 2) 0 q11EdgeS002G022082P03AtanP0 q11EdgeS002G022082P03AtanP1 q11EdgeS002G022082P03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_b7a63b0ea3266bcf : q11EdgeS002G022082P03AtanP2 = N3.frac (155393400193175688445036098993432875655200161) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G022082P03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G022082P03AtanP2_exact : (q11EdgeS002G022082P03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G022082P03AtanP2 := by
  have hBridge1 : q11EdgeS002G022082P03AtanP2 = N3.frac (155393400193175688445036098993432875655200161) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_b7a63b0ea3266bcf
  have hBridge2 : q11EdgeS002G022082P03AtanP1 = N3.frac (12465688917712317452881) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_87f631898020d7cd
  have hBridge3 : q11EdgeS002G022082P03AtanDown = N3.frac (111649849609) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (111649849609 : Int) * (111649849609 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12465688917712317452881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G022082P03AtanDown * q11EdgeS002G022082P03AtanDown) = N3.frac (12465688917712317452881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G022082P03AtanDown ^ 2) = (q11EdgeS002G022082P03AtanDown * q11EdgeS002G022082P03AtanDown) := pow_two q11EdgeS002G022082P03AtanDown
  have hBridge10 : (q11EdgeS002G022082P03AtanDown ^ 2) = N3.frac (12465688917712317452881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (12465688917712317452881 : Int) * (12465688917712317452881 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (155393400193175688445036098993432875655200161 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G022082P03AtanP1 * (q11EdgeS002G022082P03AtanDown ^ 2)) = N3.frac (155393400193175688445036098993432875655200161) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (155393400193175688445036098993432875655200161 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (155393400193175688445036098993432875655200161 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G022082P03AtanP1 * (q11EdgeS002G022082P03AtanDown ^ 2)) = q11EdgeS002G022082P03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G022082P03AtanDown ^ 2) 1 q11EdgeS002G022082P03AtanP1 q11EdgeS002G022082P03AtanP2 q11EdgeS002G022082P03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_f145174729d196e9 : q11EdgeS002G022082P03AtanP3 = N3.frac (1937085786673705269503252262639052791441566434327275009685741113841) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G022082P03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G022082P03AtanP3_exact : (q11EdgeS002G022082P03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G022082P03AtanP3 := by
  have hBridge1 : q11EdgeS002G022082P03AtanP3 = N3.frac (1937085786673705269503252262639052791441566434327275009685741113841) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f145174729d196e9
  have hBridge2 : q11EdgeS002G022082P03AtanP2 = N3.frac (155393400193175688445036098993432875655200161) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_b7a63b0ea3266bcf
  have hBridge3 : q11EdgeS002G022082P03AtanDown = N3.frac (111649849609) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (111649849609 : Int) * (111649849609 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12465688917712317452881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G022082P03AtanDown * q11EdgeS002G022082P03AtanDown) = N3.frac (12465688917712317452881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G022082P03AtanDown ^ 2) = (q11EdgeS002G022082P03AtanDown * q11EdgeS002G022082P03AtanDown) := pow_two q11EdgeS002G022082P03AtanDown
  have hBridge10 : (q11EdgeS002G022082P03AtanDown ^ 2) = N3.frac (12465688917712317452881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (155393400193175688445036098993432875655200161 : Int) * (12465688917712317452881 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (1937085786673705269503252262639052791441566434327275009685741113841 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G022082P03AtanP2 * (q11EdgeS002G022082P03AtanDown ^ 2)) = N3.frac (1937085786673705269503252262639052791441566434327275009685741113841) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1937085786673705269503252262639052791441566434327275009685741113841 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (1937085786673705269503252262639052791441566434327275009685741113841 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G022082P03AtanP2 * (q11EdgeS002G022082P03AtanDown ^ 2)) = q11EdgeS002G022082P03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G022082P03AtanDown ^ 2) 2 q11EdgeS002G022082P03AtanP2 q11EdgeS002G022082P03AtanP3 q11EdgeS002G022082P03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_51730949bd92403a : q11EdgeS002G022082P03AtanP4 = N3.frac (24147108823596454086946591696865877853519697276990869957699360553383940714673000974425921) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G022082P03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G022082P03AtanP4_exact : (q11EdgeS002G022082P03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G022082P03AtanP4 := by
  have hBridge1 : q11EdgeS002G022082P03AtanP4 = N3.frac (24147108823596454086946591696865877853519697276990869957699360553383940714673000974425921) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_51730949bd92403a
  have hBridge2 : q11EdgeS002G022082P03AtanP3 = N3.frac (1937085786673705269503252262639052791441566434327275009685741113841) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f145174729d196e9
  have hBridge3 : q11EdgeS002G022082P03AtanDown = N3.frac (111649849609) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (111649849609 : Int) * (111649849609 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12465688917712317452881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G022082P03AtanDown * q11EdgeS002G022082P03AtanDown) = N3.frac (12465688917712317452881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G022082P03AtanDown ^ 2) = (q11EdgeS002G022082P03AtanDown * q11EdgeS002G022082P03AtanDown) := pow_two q11EdgeS002G022082P03AtanDown
  have hBridge10 : (q11EdgeS002G022082P03AtanDown ^ 2) = N3.frac (12465688917712317452881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1937085786673705269503252262639052791441566434327275009685741113841 : Int) * (12465688917712317452881 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (24147108823596454086946591696865877853519697276990869957699360553383940714673000974425921 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G022082P03AtanP3 * (q11EdgeS002G022082P03AtanDown ^ 2)) = N3.frac (24147108823596454086946591696865877853519697276990869957699360553383940714673000974425921) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (24147108823596454086946591696865877853519697276990869957699360553383940714673000974425921 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (24147108823596454086946591696865877853519697276990869957699360553383940714673000974425921 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G022082P03AtanP3 * (q11EdgeS002G022082P03AtanDown ^ 2)) = q11EdgeS002G022082P03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G022082P03AtanDown ^ 2) 3 q11EdgeS002G022082P03AtanP3 q11EdgeS002G022082P03AtanP4 q11EdgeS002G022082P03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_42a180106a968b3b : q11EdgeS002G022082P03AtanP5 = N3.frac (301010346857099632843814029011582455902292045570281385126989505684865889336833182801157586684141060067942528401) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G022082P03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G022082P03AtanP5_exact : (q11EdgeS002G022082P03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G022082P03AtanP5 := by
  have hBridge1 : q11EdgeS002G022082P03AtanP5 = N3.frac (301010346857099632843814029011582455902292045570281385126989505684865889336833182801157586684141060067942528401) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_42a180106a968b3b
  have hBridge2 : q11EdgeS002G022082P03AtanP4 = N3.frac (24147108823596454086946591696865877853519697276990869957699360553383940714673000974425921) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_51730949bd92403a
  have hBridge3 : q11EdgeS002G022082P03AtanDown = N3.frac (111649849609) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (111649849609 : Int) * (111649849609 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12465688917712317452881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G022082P03AtanDown * q11EdgeS002G022082P03AtanDown) = N3.frac (12465688917712317452881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G022082P03AtanDown ^ 2) = (q11EdgeS002G022082P03AtanDown * q11EdgeS002G022082P03AtanDown) := pow_two q11EdgeS002G022082P03AtanDown
  have hBridge10 : (q11EdgeS002G022082P03AtanDown ^ 2) = N3.frac (12465688917712317452881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (24147108823596454086946591696865877853519697276990869957699360553383940714673000974425921 : Int) * (12465688917712317452881 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (301010346857099632843814029011582455902292045570281385126989505684865889336833182801157586684141060067942528401 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G022082P03AtanP4 * (q11EdgeS002G022082P03AtanDown ^ 2)) = N3.frac (301010346857099632843814029011582455902292045570281385126989505684865889336833182801157586684141060067942528401) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (301010346857099632843814029011582455902292045570281385126989505684865889336833182801157586684141060067942528401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (301010346857099632843814029011582455902292045570281385126989505684865889336833182801157586684141060067942528401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G022082P03AtanP4 * (q11EdgeS002G022082P03AtanDown ^ 2)) = q11EdgeS002G022082P03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G022082P03AtanDown ^ 2) 4 q11EdgeS002G022082P03AtanP4 q11EdgeS002G022082P03AtanP5 q11EdgeS002G022082P03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_27a52ba297c2eac9 : q11EdgeS002G022082P03AtanP6 = N3.frac (3752301344933287599469977267617345784815627840398142781659331733915246972754570826484718974126684820998718765866207474349895321773281) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS002G022082P03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G022082P03AtanP6_exact : (q11EdgeS002G022082P03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G022082P03AtanP6 := by
  have hBridge1 : q11EdgeS002G022082P03AtanP6 = N3.frac (3752301344933287599469977267617345784815627840398142781659331733915246972754570826484718974126684820998718765866207474349895321773281) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_27a52ba297c2eac9
  have hBridge2 : q11EdgeS002G022082P03AtanP5 = N3.frac (301010346857099632843814029011582455902292045570281385126989505684865889336833182801157586684141060067942528401) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_42a180106a968b3b
  have hBridge3 : q11EdgeS002G022082P03AtanDown = N3.frac (111649849609) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (111649849609 : Int) * (111649849609 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12465688917712317452881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G022082P03AtanDown * q11EdgeS002G022082P03AtanDown) = N3.frac (12465688917712317452881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G022082P03AtanDown ^ 2) = (q11EdgeS002G022082P03AtanDown * q11EdgeS002G022082P03AtanDown) := pow_two q11EdgeS002G022082P03AtanDown
  have hBridge10 : (q11EdgeS002G022082P03AtanDown ^ 2) = N3.frac (12465688917712317452881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (301010346857099632843814029011582455902292045570281385126989505684865889336833182801157586684141060067942528401 : Int) * (12465688917712317452881 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (3752301344933287599469977267617345784815627840398142781659331733915246972754570826484718974126684820998718765866207474349895321773281 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G022082P03AtanP5 * (q11EdgeS002G022082P03AtanDown ^ 2)) = N3.frac (3752301344933287599469977267617345784815627840398142781659331733915246972754570826484718974126684820998718765866207474349895321773281) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3752301344933287599469977267617345784815627840398142781659331733915246972754570826484718974126684820998718765866207474349895321773281 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (3752301344933287599469977267617345784815627840398142781659331733915246972754570826484718974126684820998718765866207474349895321773281 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G022082P03AtanP5 * (q11EdgeS002G022082P03AtanDown ^ 2)) = q11EdgeS002G022082P03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G022082P03AtanDown ^ 2) 5 q11EdgeS002G022082P03AtanP5 q11EdgeS002G022082P03AtanP6 q11EdgeS002G022082P03AtanP5_exact hBridge19
def q11EdgeS002G022082P03AtanSeries : QI := ⟨((15646476631455146203289086323831653541444446973847629530270385126971842317230718591822480825205967336454431282588138182838704186479026964359683729023663394447951 : Rat) / (45045 * 2 ^ 520)), ((15646476631598668647832356882356945648059458219130331629031250179509341393526175596005389940212269923780579539167113859696325139466938076160562964679117600529841 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS002G022082P03AtanShifted : QI := ⟨((15646476631455146203289086323831653541444446973847629530270385126971842317230718591822480825205967336454431282588138182838704186479026964359683729023663394447951 : Rat) / (45045 * 2 ^ 520)), ((15646476631598668647832356882356945648059458219130331629031250179509341393526175596005389940212269923780579539167113859696325139466938076160562964679117600529841 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS002G022082P03AtanPositive : QI := ⟨((4333841737575974877178211186160448739541490768506708270923731655697275555746795684906994361151529328745734345546877559729512786080019041835316266696612621997302006376849124307 : Rat) / (859165191650390625 * 2 ^ 520)), ((4333841737578712350576731323661721902252508578355860940686164122877048639561624386316914883779296340950778138349935492162259706357700092134514124277352068573100679868535624749 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS002G022082P03AtanValue : QI := ⟨((1615840374227 : Rat) / 1099511627776), ((1615840374229 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_245d4ccf5ef91207 : q11EdgeS002G022082P03AtanSeries.lo = N3.frac (15646476631455146203289086323831653541444446973847629530270385126971842317230718591822480825205967336454431282588138182838704186479026964359683729023663394447951) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G022082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9f7dfd331a8ca699 : q11EdgeS002G022082P03AtanSeries.hi = N3.frac (15646476631598668647832356882356945648059458219130331629031250179509341393526175596005389940212269923780579539167113859696325139466938076160562964679117600529841) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G022082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G022082P03AtanSeries_exact : atser q11EdgeS002G022082P03AtanRatio = q11EdgeS002G022082P03AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G022082P03AtanRatio q11EdgeS002G022082P03AtanDown q11EdgeS002G022082P03AtanUp q11EdgeS002G022082P03AtanH0 q11EdgeS002G022082P03AtanP6 q11EdgeS002G022082P03AtanSeries
    q11EdgeS002G022082P03AtanDown_exact q11EdgeS002G022082P03AtanUp_exact q11EdgeS002G022082P03AtanH0_exact q11EdgeS002G022082P03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G022082P03AtanDown = N3.frac (111649849609) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G022082P03AtanUp = N3.frac (55824924805) (549755813888) := rfl
  have hBridge6 : q11EdgeS002G022082P03AtanH0 = N3.frac (8916931039750035919216012406663058995353866659217217678528573736612896958125883381859828259762574297660358618081456470480533) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_edc913c091433ee2
  have hBridge7 : q11EdgeS002G022082P03AtanP6 = N3.frac (3752301344933287599469977267617345784815627840398142781659331733915246972754570826484718974126684820998718765866207474349895321773281) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_27a52ba297c2eac9
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (111649849609 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 111649849609 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G022082P03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (111649849609 : Int) * (8916931039750035919216012406663058995353866659217217678528573736612896958125883381859828259762574297660358618081456470480533 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (995574009561915511332815858388608686367153842238241607471131366102097122424568450074922143921059606380467840269801683040831457412161597 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G022082P03AtanDown * q11EdgeS002G022082P03AtanH0) = N3.frac (995574009561915511332815858388608686367153842238241607471131366102097122424568450074922143921059606380467840269801683040831457412161597) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (111649849609 : Int) * (3752301344933287599469977267617345784815627840398142781659331733915246972754570826484718974126684820998718765866207474349895321773281 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (418943880849449994618767590040125402634414924173366096255173311563078529260140353244357707597873122378250035390648147126357537720879486844497129 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G022082P03AtanDown * q11EdgeS002G022082P03AtanP6) = N3.frac (418943880849449994618767590040125402634414924173366096255173311563078529260140353244357707597873122378250035390648147126357537720879486844497129) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (418943880849449994618767590040125402634414924173366096255173311563078529260140353244357707597873122378250035390648147126357537720879486844497129 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (418943880849449994618767590040125402634414924173366096255173311563078529260140353244357707597873122378250035390648147126357537720879486844497129 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G022082P03AtanDown * q11EdgeS002G022082P03AtanP6) / (13 : Rat)) = N3.frac (418943880849449994618767590040125402634414924173366096255173311563078529260140353244357707597873122378250035390648147126357537720879486844497129) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((995574009561915511332815858388608686367153842238241607471131366102097122424568450074922143921059606380467840269801683040831457412161597 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (418943880849449994618767590040125402634414924173366096255173311563078529260140353244357707597873122378250035390648147126357537720879486844497129 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (15646476631455146203289086323831653541444446973847629530270385126971842317230718591822480825205967336454431282588138182838704186479026964359683729023663394447951 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G022082P03AtanDown * q11EdgeS002G022082P03AtanH0) - ((q11EdgeS002G022082P03AtanDown * q11EdgeS002G022082P03AtanP6) / (13 : Rat))) = N3.frac (15646476631455146203289086323831653541444446973847629530270385126971842317230718591822480825205967336454431282588138182838704186479026964359683729023663394447951) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((995574009561915511332815858388608686367153842238241607471131366102097122424568450074922143921059606380467840269801683040831457412161597 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (418943880849449994618767590040125402634414924173366096255173311563078529260140353244357707597873122378250035390648147126357537720879486844497129 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (15646476631458049484383373012294361600843425042887886025694906554018890668279850726030253597853950735368084543326219455583961378138612622096089423867495759551921 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G022082P03AtanDown * q11EdgeS002G022082P03AtanH0) + ((q11EdgeS002G022082P03AtanDown * q11EdgeS002G022082P03AtanP6) / (13 : Rat))) = N3.frac (15646476631458049484383373012294361600843425042887886025694906554018890668279850726030253597853950735368084543326219455583961378138612622096089423867495759551921) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((55824924805 : Int) * 1099511627776 - (111649849609 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS002G022082P03AtanUp - q11EdgeS002G022082P03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((15646476631458049484383373012294361600843425042887886025694906554018890668279850726030253597853950735368084543326219455583961378138612622096089423867495759551921 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (15646476631598668647832356882356945648059458219130331629031250179509341393526175596005389940212269923780579539167113859696325139466938076160562964679117600529841 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G022082P03AtanDown * q11EdgeS002G022082P03AtanH0) + ((q11EdgeS002G022082P03AtanDown * q11EdgeS002G022082P03AtanP6) / (13 : Rat))) + (q11EdgeS002G022082P03AtanUp - q11EdgeS002G022082P03AtanDown)) = N3.frac (15646476631598668647832356882356945648059458219130331629031250179509341393526175596005389940212269923780579539167113859696325139466938076160562964679117600529841) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G022082P03AtanSeries.lo = N3.frac (15646476631455146203289086323831653541444446973847629530270385126971842317230718591822480825205967336454431282588138182838704186479026964359683729023663394447951) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_245d4ccf5ef91207
  have hBridge52 : q11EdgeS002G022082P03AtanSeries.hi = N3.frac (15646476631598668647832356882356945648059458219130331629031250179509341393526175596005389940212269923780579539167113859696325139466938076160562964679117600529841) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9f7dfd331a8ca699
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (15646476631455146203289086323831653541444446973847629530270385126971842317230718591822480825205967336454431282588138182838704186479026964359683729023663394447951 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (15646476631455146203289086323831653541444446973847629530270385126971842317230718591822480825205967336454431282588138182838704186479026964359683729023663394447951 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G022082P03AtanDown * q11EdgeS002G022082P03AtanH0) - ((q11EdgeS002G022082P03AtanDown * q11EdgeS002G022082P03AtanP6) / (13 : Rat))) = q11EdgeS002G022082P03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (15646476631598668647832356882356945648059458219130331629031250179509341393526175596005389940212269923780579539167113859696325139466938076160562964679117600529841 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (15646476631598668647832356882356945648059458219130331629031250179509341393526175596005389940212269923780579539167113859696325139466938076160562964679117600529841 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G022082P03AtanDown * q11EdgeS002G022082P03AtanH0) + ((q11EdgeS002G022082P03AtanDown * q11EdgeS002G022082P03AtanP6) / (13 : Rat))) + (q11EdgeS002G022082P03AtanUp - q11EdgeS002G022082P03AtanDown)) = q11EdgeS002G022082P03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_88fb97f1d340fb83 : q11EdgeS002G022082P03AtanShifted.lo = N3.frac (15646476631455146203289086323831653541444446973847629530270385126971842317230718591822480825205967336454431282588138182838704186479026964359683729023663394447951) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G022082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ff3636f176978ef6 : q11EdgeS002G022082P03AtanShifted.hi = N3.frac (15646476631598668647832356882356945648059458219130331629031250179509341393526175596005389940212269923780579539167113859696325139466938076160562964679117600529841) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G022082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G022082P03AtanShifted_exact : atanS q11EdgeS002G022082P03AtanReduced = q11EdgeS002G022082P03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G022082P03AtanReduced q11EdgeS002G022082P03AtanRatio q11EdgeS002G022082P03AtanIndex q11EdgeS002G022082P03AtanSeries q11EdgeS002G022082P03AtanShifted
    q11EdgeS002G022082P03AtanIndex_exact q11EdgeS002G022082P03AtanRatio_exact q11EdgeS002G022082P03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G022082P03AtanSeries.lo = N3.frac (15646476631455146203289086323831653541444446973847629530270385126971842317230718591822480825205967336454431282588138182838704186479026964359683729023663394447951) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_245d4ccf5ef91207
  have hBridge5 : q11EdgeS002G022082P03AtanSeries.hi = N3.frac (15646476631598668647832356882356945648059458219130331629031250179509341393526175596005389940212269923780579539167113859696325139466938076160562964679117600529841) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9f7dfd331a8ca699
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (15646476631455146203289086323831653541444446973847629530270385126971842317230718591822480825205967336454431282588138182838704186479026964359683729023663394447951 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (15646476631455146203289086323831653541444446973847629530270385126971842317230718591822480825205967336454431282588138182838704186479026964359683729023663394447951 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G022082P03AtanSeries.lo) = N3.frac (15646476631455146203289086323831653541444446973847629530270385126971842317230718591822480825205967336454431282588138182838704186479026964359683729023663394447951) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (15646476631598668647832356882356945648059458219130331629031250179509341393526175596005389940212269923780579539167113859696325139466938076160562964679117600529841 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (15646476631598668647832356882356945648059458219130331629031250179509341393526175596005389940212269923780579539167113859696325139466938076160562964679117600529841 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G022082P03AtanSeries.hi) = N3.frac (15646476631598668647832356882356945648059458219130331629031250179509341393526175596005389940212269923780579539167113859696325139466938076160562964679117600529841) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G022082P03AtanShifted.lo = N3.frac (15646476631455146203289086323831653541444446973847629530270385126971842317230718591822480825205967336454431282588138182838704186479026964359683729023663394447951) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_88fb97f1d340fb83
  have hBridge17 : q11EdgeS002G022082P03AtanShifted.hi = N3.frac (15646476631598668647832356882356945648059458219130331629031250179509341393526175596005389940212269923780579539167113859696325139466938076160562964679117600529841) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ff3636f176978ef6
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (15646476631455146203289086323831653541444446973847629530270385126971842317230718591822480825205967336454431282588138182838704186479026964359683729023663394447951 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (15646476631455146203289086323831653541444446973847629530270385126971842317230718591822480825205967336454431282588138182838704186479026964359683729023663394447951 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G022082P03AtanSeries.lo) = q11EdgeS002G022082P03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (15646476631598668647832356882356945648059458219130331629031250179509341393526175596005389940212269923780579539167113859696325139466938076160562964679117600529841 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (15646476631598668647832356882356945648059458219130331629031250179509341393526175596005389940212269923780579539167113859696325139466938076160562964679117600529841 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G022082P03AtanSeries.hi) = q11EdgeS002G022082P03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G022082P03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_79edd4a2c29efeca : q11EdgeS002G022082P03AtanPositive.lo = N3.frac (4333841737575974877178211186160448739541490768506708270923731655697275555746795684906994361151529328745734345546877559729512786080019041835316266696612621997302006376849124307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G022082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4f5ef6b791823260 : q11EdgeS002G022082P03AtanPositive.hi = N3.frac (4333841737578712350576731323661721902252508578355860940686164122877048639561624386316914883779296340950778138349935492162259706357700092134514124277352068573100679868535624749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G022082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G022082P03AtanPositive_exact : atanP q11EdgeS002G022082P03AtanMagnitude = q11EdgeS002G022082P03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G022082P03AtanMagnitude q11EdgeS002G022082P03AtanReduced q11EdgeS002G022082P03AtanShifted q11EdgeS002G022082P03AtanPositive
    q11EdgeS002G022082P03AtanReduced_exact q11EdgeS002G022082P03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G022082P03AtanMagnitude = N3.frac (740245425794409271997) (75168182287500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (75168182287500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 75168182287499999999 rfl
  have hInt7 : (1 : Int) * 75168182287500000000 < (740245425794409271997 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 665077243506909271996 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G022082P03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G022082P03AtanShifted.lo = N3.frac (15646476631455146203289086323831653541444446973847629530270385126971842317230718591822480825205967336454431282588138182838704186479026964359683729023663394447951) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_88fb97f1d340fb83
  have hBridge24 : q11EdgeS002G022082P03AtanShifted.hi = N3.frac (15646476631598668647832356882356945648059458219130331629031250179509341393526175596005389940212269923780579539167113859696325139466938076160562964679117600529841) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ff3636f176978ef6
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (15646476631598668647832356882356945648059458219130331629031250179509341393526175596005389940212269923780579539167113859696325139466938076160562964679117600529841 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4333841737575974877178211186160448739541490768506708270923731655697275555746795684906994361151529328745734345546877559729512786080019041835316266696612621997302006376849124307 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G022082P03AtanShifted.hi) = N3.frac (4333841737575974877178211186160448739541490768506708270923731655697275555746795684906994361151529328745734345546877559729512786080019041835316266696612621997302006376849124307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (15646476631455146203289086323831653541444446973847629530270385126971842317230718591822480825205967336454431282588138182838704186479026964359683729023663394447951 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4333841737578712350576731323661721902252508578355860940686164122877048639561624386316914883779296340950778138349935492162259706357700092134514124277352068573100679868535624749 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G022082P03AtanShifted.lo) = N3.frac (4333841737578712350576731323661721902252508578355860940686164122877048639561624386316914883779296340950778138349935492162259706357700092134514124277352068573100679868535624749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G022082P03AtanPositive.lo = N3.frac (4333841737575974877178211186160448739541490768506708270923731655697275555746795684906994361151529328745734345546877559729512786080019041835316266696612621997302006376849124307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_79edd4a2c29efeca
  have hBridge46 : q11EdgeS002G022082P03AtanPositive.hi = N3.frac (4333841737578712350576731323661721902252508578355860940686164122877048639561624386316914883779296340950778138349935492162259706357700092134514124277352068573100679868535624749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4f5ef6b791823260
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4333841737575974877178211186160448739541490768506708270923731655697275555746795684906994361151529328745734345546877559729512786080019041835316266696612621997302006376849124307 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4333841737575974877178211186160448739541490768506708270923731655697275555746795684906994361151529328745734345546877559729512786080019041835316266696612621997302006376849124307 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G022082P03AtanShifted.hi) = q11EdgeS002G022082P03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4333841737578712350576731323661721902252508578355860940686164122877048639561624386316914883779296340950778138349935492162259706357700092134514124277352068573100679868535624749 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4333841737578712350576731323661721902252508578355860940686164122877048639561624386316914883779296340950778138349935492162259706357700092134514124277352068573100679868535624749 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G022082P03AtanShifted.lo) = q11EdgeS002G022082P03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G022082P03AtanValue_exact : atanI q11EdgeS002G022082P03AtanArgument = q11EdgeS002G022082P03AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G022082P03AtanArgument q11EdgeS002G022082P03AtanMagnitude q11EdgeS002G022082P03AtanPositive q11EdgeS002G022082P03AtanValue
    q11EdgeS002G022082P03AtanMagnitude_exact q11EdgeS002G022082P03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G022082P03AtanArgument = N3.frac (740245425794409271997) (75168182287500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (75168182287500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 75168182287499999999 rfl
  have hInt7 : (0 : Int) * 75168182287500000000 ≤ (740245425794409271997 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 740245425794409271997 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G022082P03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G022082P03AtanPositive.lo = N3.frac (4333841737575974877178211186160448739541490768506708270923731655697275555746795684906994361151529328745734345546877559729512786080019041835316266696612621997302006376849124307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_79edd4a2c29efeca
  have hBridge10 : q11EdgeS002G022082P03AtanPositive.hi = N3.frac (4333841737578712350576731323661721902252508578355860940686164122877048639561624386316914883779296340950778138349935492162259706357700092134514124277352068573100679868535624749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4f5ef6b791823260
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1615840374227 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4333841737575974877178211186160448739541490768506708270923731655697275555746795684906994361151529328745734345546877559729512786080019041835316266696612621997302006376849124307 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2715707313507792275870053546216114402282135245297935886239630624736998499021893523849132085162475299717384057273034170296759112897903131401700342063325394880112748749737951232 rfl
  have hInt13 : (4333841737575974877178211186160448739541490768506708270923731655697275555746795684906994361151529328745734345546877559729512786080019041835316266696612621997302006376849124307 : Int) * 1099511627776 < ((1615840374227 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 233290285145841934824829051655869673949837573982261182605866568780808438159077782645205941013931755459849756457484697675444713524285019200043328441943443519887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS002G022082P03AtanPositive.lo) = N3.frac (1615840374227) 1099511627776 := root129_rdn_cert (1615840374227 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1615840374229 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4333841737578712350576731323661721902252508578355860940686164122877048639561624386316914883779296340950778138349935492162259706357700092134514124277352068573100679868535624749 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2776593547254533198715367353159027523018459370846036019498132838772776815666902286599542584629827946795251323101105263888548823496083196490606921847845414585878453218101428223 rfl
  have hInt17 : (4333841737578712350576731323661721902252508578355860940686164122877048639561624386316914883779296340950778138349935492162259706357700092134514124277352068573100679868535624749 : Int) * 1099511627776 ≤ (1615840374229 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 172404051399101011979515244712956553213513448434161049347364354745030121514069019894795441546579108381982490629413604083655002926104954111136748657423423814121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS002G022082P03AtanPositive.hi) = N3.frac (1615840374229) 1099511627776 := root129_rup_cert (1615840374229 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G022082P03AtanValue.lo = N3.frac (1615840374227) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G022082P03AtanValue.hi = N3.frac (1615840374229) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1615840374227 : Int) * 1099511627776 = (1615840374227 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G022082P03AtanPositive.lo) = q11EdgeS002G022082P03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1615840374229 : Int) * 1099511627776 = (1615840374229 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G022082P03AtanPositive.hi) = q11EdgeS002G022082P03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G022082P03 : EV := ⟨⟨((-538005502157 : Rat) / 1099511627776), ((-269002751075 : Rat) / 549755813888)⟩, ⟨((630721212293 : Rat) / 1099511627776), ((78840151537 : Rat) / 137438953472)⟩, ⟨((1615840374227 : Rat) / 1099511627776), ((1615840374229 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS002G022082P03AtU_exact : edge q11EdgeS002G022082P03U q11EdgeS002G022082Y = q11EdgeS002G022082P03 := by
  refine q11Edge082_exact q11EdgeS002G022082P03U q11EdgeS002G022082Y q11EdgeS002G022082P03LogArgument q11EdgeS002G022082P03AtanArgument q11EdgeS002G022082P03LogValue q11EdgeS002G022082P03AtanValue q11EdgeS002G022082P03
    q11EdgeS002G022082P03LogArgument_exact q11EdgeS002G022082P03AtanArgument_exact q11EdgeS002G022082P03LogValue_exact q11EdgeS002G022082P03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G022082P03U = N3.frac (2220736277383227815991) (1257757640114515201250) := rfl
  have hBridge5 : q11EdgeS002G022082Y = N3.frac (180403637490000000) (1006206112091612161) := rfl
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
  have hInt17 : 0 < (1257757640114515201250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1257757640114515201249 rfl
  have hInt18 : (0 : Int) * 1257757640114515201250 ≤ (2220736277383227815991 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2220736277383227815991 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G022082P03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1006206112091612161 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1006206112091612160 rfl
  have hInt22 : (0 : Int) * 1006206112091612161 ≤ (180403637490000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 180403637490000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G022082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G022082P03LogValue.lo = N3.frac (630721212293) (549755813888) := rfl
  have hBridge25 : q11EdgeS002G022082P03LogValue.hi = N3.frac (78840151537) (68719476736) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (630721212293 : Int) * (1099511627776 : Int) = (630721212293 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G022082P03LogValue.lo) = N3.frac (630721212293) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (78840151537 : Int) * (137438953472 : Int) = (78840151537 : Int) * 2 * 68719476736 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G022082P03LogValue.hi) = N3.frac (78840151537) (137438953472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G022082P03AtanValue.lo = N3.frac (1615840374227) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G022082P03AtanValue.hi = N3.frac (1615840374229) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((630721212293 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-468790415483 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G022082P03LogValue.lo) - (1 : Rat)) = N3.frac (-468790415483) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1257757640114515201250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1382919150230011003971483729920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (2220736277383227815991 : Int) * (-468790415483 : Int) * (1382919150230011003971483729920000 : Int) = (-1041059882152654103874063561388653 : Int) * 1257757640114515201250 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS002G022082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G022082P03LogValue.lo) - (1 : Rat))) = N3.frac (-1041059882152654103874063561388653) (1382919150230011003971483729920000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1006206112091612161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8643244688937568774821773312 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (180403637490000000 : Int) * (1615840374227 : Int) * (8643244688937568774821773312 : Int) = (2277370946201200366954921875 : Int) * 1006206112091612161 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G022082Y * q11EdgeS002G022082P03AtanValue.lo) = N3.frac (2277370946201200366954921875) (8643244688937568774821773312) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1382919150230011003971483729920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8643244688937568774821773312 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (1382919150230011003971483729920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-1041059882152654103874063561388653 : Int) * 8643244688937568774821773312 + (2277370946201200366954921875 : Int) * 1382919150230011003971483729920000) * (1382919150230011003971483729920000 : Int) = (-676680530760462045161276061388653 : Int) * 1382919150230011003971483729920000 * 8643244688937568774821773312 := rfl
  have hBridge57 : ((q11EdgeS002G022082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G022082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS002G022082Y * q11EdgeS002G022082P03AtanValue.lo)) = N3.frac (-676680530760462045161276061388653) (1382919150230011003971483729920000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((78840151537 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (-58598801935 : Int) * 137438953472 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G022082P03LogValue.hi) - (1 : Rat)) = N3.frac (-58598801935) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1257757640114515201250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (34572978755750275099287093248000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (2220736277383227815991 : Int) * (-58598801935 : Int) * (34572978755750275099287093248000 : Int) = (-26026497053649797376047846948517 : Int) * 1257757640114515201250 * 137438953472 := rfl
  have hBridge67 : (q11EdgeS002G022082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G022082P03LogValue.hi) - (1 : Rat))) = N3.frac (-26026497053649797376047846948517) (34572978755750275099287093248000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1006206112091612161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8643244688937568774821773312 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (180403637490000000 : Int) * (1615840374229 : Int) * (8643244688937568774821773312 : Int) = (2277370946204019173790703125 : Int) * 1006206112091612161 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS002G022082Y * q11EdgeS002G022082P03AtanValue.hi) = N3.frac (2277370946204019173790703125) (8643244688937568774821773312) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (34572978755750275099287093248000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8643244688937568774821773312 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (34572978755750275099287093248000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-26026497053649797376047846948517 : Int) * 8643244688937568774821773312 + (2277370946204019173790703125 : Int) * 34572978755750275099287093248000) * (34572978755750275099287093248000 : Int) = (-16917013268833720680885034448517 : Int) * 34572978755750275099287093248000 * 8643244688937568774821773312 := rfl
  have hBridge77 : ((q11EdgeS002G022082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G022082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS002G022082Y * q11EdgeS002G022082P03AtanValue.hi)) = N3.frac (-16917013268833720680885034448517) (34572978755750275099287093248000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1382919150230011003971483729920000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-538005502157 : Int) * 1382919150230011003971483729920000 ≤ (-676680530760462045161276061388653 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1265529826173158725225002431414272 rfl
  have hInt80 : (-676680530760462045161276061388653 : Int) * 1099511627776 < ((-538005502157 : Int)+1) * 1382919150230011003971483729920000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 117389324056852278746481298505727 rfl
  have hBridge81 : (rdn ((q11EdgeS002G022082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G022082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS002G022082Y * q11EdgeS002G022082P03AtanValue.lo))) = N3.frac (-538005502157) 1099511627776 := root129_rdn_cert (-538005502157 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (34572978755750275099287093248000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-538005502150 : Int)-1) * 34572978755750275099287093248000 < (-16917013268833720680885034448517 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19727018629924710196640437239807 rfl
  have hInt84 : (-16917013268833720680885034448517 : Int) * 1099511627776 ≤ (-538005502150 : Int) * 34572978755750275099287093248000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14845960125825564902646656008192 rfl
  have hBridge85 : (rup ((q11EdgeS002G022082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G022082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS002G022082Y * q11EdgeS002G022082P03AtanValue.hi))) = N3.frac (-538005502150) 1099511627776 := root129_rup_cert (-538005502150 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G022082P03.g.lo = N3.frac (-538005502157) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-538005502157 : Int) * 1099511627776 = (-538005502157 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G022082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G022082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS002G022082Y * q11EdgeS002G022082P03AtanValue.lo))) = q11EdgeS002G022082P03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G022082P03.g.hi = N3.frac (-269002751075) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-538005502150 : Int) * 549755813888 = (-269002751075 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G022082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G022082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS002G022082Y * q11EdgeS002G022082P03AtanValue.hi))) = q11EdgeS002G022082P03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G022082P03.l.lo = N3.frac (630721212293) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (630721212293 : Int) * 1099511627776 = (630721212293 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G022082P03LogValue.lo) = q11EdgeS002G022082P03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G022082P03.l.hi = N3.frac (78840151537) (137438953472) := rfl
  have hInt102 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (78840151537 : Int) * 137438953472 = (78840151537 : Int) * 137438953472 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G022082P03LogValue.hi) = q11EdgeS002G022082P03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G022082P03.a.lo = N3.frac (1615840374227) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1615840374227 : Int) * 1099511627776 = (1615840374227 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G022082P03AtanValue.lo = q11EdgeS002G022082P03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G022082P03.a.hi = N3.frac (1615840374229) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1615840374229 : Int) * 1099511627776 = (1615840374229 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS002G022082P03AtanValue.hi = q11EdgeS002G022082P03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G022082P03_exact : edge (q11EdgeS002G022082X - pinnedEdge 3) q11EdgeS002G022082Y = q11EdgeS002G022082P03 := by
  rw [q11EdgeS002G022082P03U_exact]
  exact q11EdgeS002G022082P03AtU_exact

end Li2Lean.P0.Q11Data
end
