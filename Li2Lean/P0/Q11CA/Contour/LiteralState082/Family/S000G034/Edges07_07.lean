/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S000G034.Coordinates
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
def q11EdgeS000G034082P07U : Rat := ((200079171309446469587 : Rat) / 156359456313169330625)
def q11EdgeS000G034082P07LogArgument : Rat := ((40121362268732840855094852918858115950569 : Rat) / 24448279578549908442893309644110562890625)
def q11EdgeS000G034082P07AtanArgument : Rat := ((200079171309446469587 : Rat) / 9470347240625000000)
theorem q11EdgeS000G034082P07U_exact : q11EdgeS000G034082X - pinnedEdge 7 = q11EdgeS000G034082P07U := by
  have hBridge1 : q11EdgeS000G034082X = N3.frac (3007868477294095732321) (1250875650505354645000) := rfl
  have hBridge2 : pinnedEdge 7 = N3.frac (36) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1250875650505354645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (156359456313169330625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3007868477294095732321 : Int) * 32 - (36 : Int) * 1250875650505354645000) * (156359456313169330625 : Int) = (200079171309446469587 : Int) * 1250875650505354645000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G034082X - pinnedEdge 7) = N3.frac (200079171309446469587) (156359456313169330625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G034082P07U = N3.frac (200079171309446469587) (156359456313169330625) := rfl
  have hInt9 : (156359456313169330625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (156359456313169330625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (200079171309446469587 : Int) * 156359456313169330625 = (200079171309446469587 : Int) * 156359456313169330625 := rfl
  have hBridge12 : (q11EdgeS000G034082X - pinnedEdge 7) = q11EdgeS000G034082P07U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G034082P07LogArgument_exact : q11EdgeS000G034082P07U ^ 2 + q11EdgeS000G034082Y ^ 2 = q11EdgeS000G034082P07LogArgument := by
  have hBridge1 : q11EdgeS000G034082P07U = N3.frac (200079171309446469587) (156359456313169330625) := rfl
  have hInt2 : (156359456313169330625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (156359456313169330625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (24448279578549908442893309644110562890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (200079171309446469587 : Int) * (200079171309446469587 : Int) * (24448279578549908442893309644110562890625 : Int) = (40031674791874827303444462293858115950569 : Int) * 156359456313169330625 * 156359456313169330625 := rfl
  have hBridge6 : (q11EdgeS000G034082P07U * q11EdgeS000G034082P07U) = N3.frac (40031674791874827303444462293858115950569) (24448279578549908442893309644110562890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G034082P07U ^ 2) = (q11EdgeS000G034082P07U * q11EdgeS000G034082P07U) := pow_two q11EdgeS000G034082P07U
  have hBridge8 : (q11EdgeS000G034082P07U ^ 2) = N3.frac (40031674791874827303444462293858115950569) (24448279578549908442893309644110562890625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G034082Y = N3.frac (15152555585000000) (250175130101070929) := rfl
  have hInt10 : (250175130101070929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (250175130101070929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (62587595721087765613806872688923041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (15152555585000000 : Int) * (15152555585000000 : Int) * (62587595721087765613806872688923041 : Int) = (229599940756514692225000000000000 : Int) * 250175130101070929 * 250175130101070929 := rfl
  have hBridge14 : (q11EdgeS000G034082Y * q11EdgeS000G034082Y) = N3.frac (229599940756514692225000000000000) (62587595721087765613806872688923041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G034082Y ^ 2) = (q11EdgeS000G034082Y * q11EdgeS000G034082Y) := pow_two q11EdgeS000G034082Y
  have hBridge16 : (q11EdgeS000G034082Y ^ 2) = N3.frac (229599940756514692225000000000000) (62587595721087765613806872688923041) := hBridge15.trans hBridge14
  have hInt17 : (24448279578549908442893309644110562890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (62587595721087765613806872688923041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (24448279578549908442893309644110562890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((40031674791874827303444462293858115950569 : Int) * 62587595721087765613806872688923041 + (229599940756514692225000000000000 : Int) * 24448279578549908442893309644110562890625) * (24448279578549908442893309644110562890625 : Int) = (40121362268732840855094852918858115950569 : Int) * 24448279578549908442893309644110562890625 * 62587595721087765613806872688923041 := rfl
  have hBridge21 : ((q11EdgeS000G034082P07U ^ 2) + (q11EdgeS000G034082Y ^ 2)) = N3.frac (40121362268732840855094852918858115950569) (24448279578549908442893309644110562890625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G034082P07LogArgument = N3.frac (40121362268732840855094852918858115950569) (24448279578549908442893309644110562890625) := rfl
  have hInt23 : (24448279578549908442893309644110562890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (24448279578549908442893309644110562890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (40121362268732840855094852918858115950569 : Int) * 24448279578549908442893309644110562890625 = (40121362268732840855094852918858115950569 : Int) * 24448279578549908442893309644110562890625 := rfl
  have hBridge26 : ((q11EdgeS000G034082P07U ^ 2) + (q11EdgeS000G034082Y ^ 2)) = q11EdgeS000G034082P07LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G034082P07AtanArgument_exact : q11EdgeS000G034082P07U / q11EdgeS000G034082Y = q11EdgeS000G034082P07AtanArgument := by
  have hBridge1 : q11EdgeS000G034082P07U = N3.frac (200079171309446469587) (156359456313169330625) := rfl
  have hBridge2 : q11EdgeS000G034082Y = N3.frac (15152555585000000) (250175130101070929) := rfl
  have hInt3 : (156359456313169330625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250175130101070929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (9470347240625000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (15152555585000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (200079171309446469587 : Int) * 250175130101070929 * (9470347240625000000 : Int) = (200079171309446469587 : Int) * 156359456313169330625 * (15152555585000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G034082P07U / q11EdgeS000G034082Y) = N3.frac (200079171309446469587) (9470347240625000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G034082P07AtanArgument = N3.frac (200079171309446469587) (9470347240625000000) := rfl
  have hInt10 : (9470347240625000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (9470347240625000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (200079171309446469587 : Int) * 9470347240625000000 = (200079171309446469587 : Int) * 9470347240625000000 := rfl
  have hBridge13 : (q11EdgeS000G034082P07U / q11EdgeS000G034082Y) = q11EdgeS000G034082P07AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G034082P07LogK : Int := 1
def q11EdgeS000G034082P07LogDown : Rat := ((451094157719 : Rat) / 549755813888)
def q11EdgeS000G034082P07LogUp : Rat := ((902188315439 : Rat) / 1099511627776)
def q11EdgeS000G034082P07LogY : Rat := ((-98661656169 : Rat) / 1000849971607)
theorem q11EdgeS000G034082P07LogK_exact : logRed q11EdgeS000G034082P07LogArgument = q11EdgeS000G034082P07LogK := by
  have hBridge1 : q11EdgeS000G034082P07LogArgument = N3.frac (40121362268732840855094852918858115950569) (24448279578549908442893309644110562890625) := rfl
  have hInt2 : (24448279578549908442893309644110562890625 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (8270395813265423498550668973430517930904 : Int) * 40121362268732840855094852918858115950569 + (-13572306610112583937873360589596384650455 : Int) * 24448279578549908442893309644110562890625 = 1 := rfl
  have hBridge4 : q11EdgeS000G034082P07LogArgument.num = (40121362268732840855094852918858115950569 : Int) ∧ q11EdgeS000G034082P07LogArgument.den = (24448279578549908442893309644110562890625 : Nat) := N3.canonical hInt2 (8270395813265423498550668973430517930904) (-13572306610112583937873360589596384650455) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 134 ≤ 40121362268732840855094852918858115950569 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (40121362268732840855094852918858115950569 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 40121362268732840855094852918858115950569 = 134 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 134 ≤ 24448279578549908442893309644110562890625 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (24448279578549908442893309644110562890625 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 24448279578549908442893309644110562890625 = 134 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (24448279578549908442893309644110562890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (24448279578549908442893309644110562890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (40121362268732840855094852918858115950569 : Int) * 1 * (24448279578549908442893309644110562890625 : Int) = (40121362268732840855094852918858115950569 : Int) * 24448279578549908442893309644110562890625 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS000G034082P07LogArgument / pow2z (0 : Int)) = N3.frac (40121362268732840855094852918858115950569) (24448279578549908442893309644110562890625) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (24448279578549908442893309644110562890625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24448279578549908442893309644110562890624 rfl
  have hInt41 : (4 : Int) * 24448279578549908442893309644110562890625 < (40121362268732840855094852918858115950569 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22570968491998888793711320180132096289206 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS000G034082P07LogArgument / pow2z (0 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (134 : Int) - 134 = 0 := rfl
  have he : (Nat.log2 q11EdgeS000G034082P07LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G034082P07LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 40121362268732840855094852918858115950569 : Int) - (Nat.log2 24448279578549908442893309644110562890625 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS000G034082P07LogArgument (0) he hBridge42
theorem q11EdgeS000G034082P07LogDown_exact : rdn (q11EdgeS000G034082P07LogArgument / pow2z q11EdgeS000G034082P07LogK) = q11EdgeS000G034082P07LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G034082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G034082P07LogK]
  have hBridge8 : pow2z q11EdgeS000G034082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G034082P07LogArgument = N3.frac (40121362268732840855094852918858115950569) (24448279578549908442893309644110562890625) := rfl
  have hInt10 : (24448279578549908442893309644110562890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (48896559157099816885786619288221125781250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (40121362268732840855094852918858115950569 : Int) * 1 * (48896559157099816885786619288221125781250 : Int) = (40121362268732840855094852918858115950569 : Int) * 24448279578549908442893309644110562890625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G034082P07LogArgument / pow2z q11EdgeS000G034082P07LogK) = N3.frac (40121362268732840855094852918858115950569) (48896559157099816885786619288221125781250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (48896559157099816885786619288221125781250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (902188315438 : Int) * 48896559157099816885786619288221125781250 ≤ (40121362268732840855094852918858115950569 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 26637203648000174531735851768821557467044 rfl
  have hInt18 : (40121362268732840855094852918858115950569 : Int) * 1099511627776 < ((902188315438 : Int)+1) * 48896559157099816885786619288221125781250 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22259355509099642354050767519399568314205 rfl
  have hBridge19 : (rdn (q11EdgeS000G034082P07LogArgument / pow2z q11EdgeS000G034082P07LogK)) = N3.frac (902188315438) 1099511627776 := root129_rdn_cert (902188315438 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G034082P07LogDown = N3.frac (451094157719) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (902188315438 : Int) * 549755813888 = (451094157719 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G034082P07LogArgument / pow2z q11EdgeS000G034082P07LogK)) = q11EdgeS000G034082P07LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G034082P07LogUp_exact : rup (q11EdgeS000G034082P07LogArgument / pow2z q11EdgeS000G034082P07LogK) = q11EdgeS000G034082P07LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G034082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G034082P07LogK]
  have hBridge8 : pow2z q11EdgeS000G034082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G034082P07LogArgument = N3.frac (40121362268732840855094852918858115950569) (24448279578549908442893309644110562890625) := rfl
  have hInt10 : (24448279578549908442893309644110562890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (48896559157099816885786619288221125781250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (40121362268732840855094852918858115950569 : Int) * 1 * (48896559157099816885786619288221125781250 : Int) = (40121362268732840855094852918858115950569 : Int) * 24448279578549908442893309644110562890625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G034082P07LogArgument / pow2z q11EdgeS000G034082P07LogK) = N3.frac (40121362268732840855094852918858115950569) (48896559157099816885786619288221125781250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (48896559157099816885786619288221125781250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((902188315439 : Int)-1) * 48896559157099816885786619288221125781250 < (40121362268732840855094852918858115950569 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26637203648000174531735851768821557467043 rfl
  have hInt18 : (40121362268732840855094852918858115950569 : Int) * 1099511627776 ≤ (902188315439 : Int) * 48896559157099816885786619288221125781250 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 22259355509099642354050767519399568314206 rfl
  have hBridge19 : (rup (q11EdgeS000G034082P07LogArgument / pow2z q11EdgeS000G034082P07LogK)) = N3.frac (902188315439) 1099511627776 := root129_rup_cert (902188315439 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G034082P07LogUp = N3.frac (902188315439) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (902188315439 : Int) * 1099511627776 = (902188315439 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G034082P07LogArgument / pow2z q11EdgeS000G034082P07LogK)) = q11EdgeS000G034082P07LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G034082P07LogY_exact : logCoordinate q11EdgeS000G034082P07LogDown = q11EdgeS000G034082P07LogY := by
  have hBridge1 : q11EdgeS000G034082P07LogDown = N3.frac (451094157719) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((451094157719 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-98661656169 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS000G034082P07LogDown - (1 : Rat)) = N3.frac (-98661656169) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((451094157719 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1000849971607 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS000G034082P07LogDown + (1 : Rat)) = N3.frac (1000849971607) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1000849971607 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1000849971607 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-98661656169 : Int) * 549755813888 * (1000849971607 : Int) = (-98661656169 : Int) * 549755813888 * (1000849971607 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G034082P07LogDown - (1 : Rat)) / (q11EdgeS000G034082P07LogDown + (1 : Rat))) = N3.frac (-98661656169) (1000849971607) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G034082P07LogDown = ((q11EdgeS000G034082P07LogDown - (1 : Rat)) / (q11EdgeS000G034082P07LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G034082P07LogDown = N3.frac (-98661656169) (1000849971607) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G034082P07LogY = N3.frac (-98661656169) (1000849971607) := rfl
  have hInt23 : (1000849971607 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1000849971607 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-98661656169 : Int) * 1000849971607 = (-98661656169 : Int) * 1000849971607 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G034082P07LogDown = q11EdgeS000G034082P07LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G034082P07LogH0 : Rat := ((389550052191136451219701938264197585543698025692373121950388661660887127610998583224477597580079088437408052820362717118668 : Rat) / 388284935575192634925571553950022642750342992438154631036035397055598163142551682650907962975491756941434663656289715590865)
def q11EdgeS000G034082P07LogH1 : Rat := ((389901594889269371502492170483550770671904525451228652725192302451358479178590649664941166707308769 : Rat) / 1162877141497567597634654524163355540785693612683483417677794705590226184230655742895377093168057155)
def q11EdgeS000G034082P07LogH2 : Rat := ((77934814038367254886107724648303984499268236174261808842429341538711025248 : Rat) / 386967611302230230101157440061301132617449282631450375569730328687022866865)
def q11EdgeS000G034082P07LogH3 : Rat := ((11121532189319284895799124372005713384433635780375 : Rat) / 77262125216828245108303316020789169877009081175277)
def q11EdgeS000G034082P07LogH4 : Rat := ((11106314423905149549595988 : Rat) / 99168365900907537910082451)
def q11EdgeS000G034082P07LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G034082P07LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G034082P07LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G034082P07LogP1 : Rat := ((9734122398009975756561 : Rat) / 1001700665665732706162449)
def q11EdgeS000G034082P07LogP2 : Rat := ((94753138859439480874754950622274964334546721 : Rat) / 1003404223595172014393549558711547660740377677601)
def q11EdgeS000G034082P07LogP3 : Rat := ((922338651253419258755097195071789538761499792571763353450976786481 : Rat) / 1005110678707091506756253091068314630175192941899871105375922931654604849)
def q11EdgeS000G034082P07LogP4 : Rat := ((8978157323716220206584254391259491684736334412302466876552691639599293645107596531851841 : Rat) / 1006820035928629954662038549059182286394539924401284344309778965878983709290611032809850297115201)
def q11EdgeS000G034082P07LogP5 : Rat := ((87394482297643359620639730028716827089629607462439143005273273129271083706506861021637273607288279848335678801 : Rat) / 1008532300195305545261224815454604266884007772566635405288403628715839384785848526365994709027251316730999126379973287249)
def q11EdgeS000G034082P07LogP6 : Rat := ((850708587595976555579413893260779329030507956130327280731258881920307277433258565225825313669587214109726432234463323530729464363361 : Rat) / 1010247476451030132027616649133367235238633092442789133396797363996802420892086291226204495601901458373591572325397356159768998394292346334312801)
theorem q11EdgeS000G034082P07LogH6_exact : hsum (q11EdgeS000G034082P07LogY ^ 2) 6 0 = q11EdgeS000G034082P07LogH6 := by
  have hBridge1 : q11EdgeS000G034082P07LogY = N3.frac (-98661656169) (1000849971607) := rfl
  have hInt2 : (1000849971607 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1000849971607 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1001700665665732706162449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-98661656169 : Int) * (-98661656169 : Int) * (1001700665665732706162449 : Int) = (9734122398009975756561 : Int) * 1000849971607 * 1000849971607 := rfl
  have hBridge6 : (q11EdgeS000G034082P07LogY * q11EdgeS000G034082P07LogY) = N3.frac (9734122398009975756561) (1001700665665732706162449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G034082P07LogY ^ 2) = (q11EdgeS000G034082P07LogY * q11EdgeS000G034082P07LogY) := pow_two q11EdgeS000G034082P07LogY
  have hBridge8 : (q11EdgeS000G034082P07LogY ^ 2) = N3.frac (9734122398009975756561) (1001700665665732706162449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G034082P07LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G034082P07LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G034082P07LogH5_exact : hsum (q11EdgeS000G034082P07LogY ^ 2) 5 1 = q11EdgeS000G034082P07LogH5 := by
  have hBridge1 : q11EdgeS000G034082P07LogY = N3.frac (-98661656169) (1000849971607) := rfl
  have hInt2 : (1000849971607 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1000849971607 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1001700665665732706162449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-98661656169 : Int) * (-98661656169 : Int) * (1001700665665732706162449 : Int) = (9734122398009975756561 : Int) * 1000849971607 * 1000849971607 := rfl
  have hBridge6 : (q11EdgeS000G034082P07LogY * q11EdgeS000G034082P07LogY) = N3.frac (9734122398009975756561) (1001700665665732706162449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G034082P07LogY ^ 2) = (q11EdgeS000G034082P07LogY * q11EdgeS000G034082P07LogY) := pow_two q11EdgeS000G034082P07LogY
  have hBridge8 : (q11EdgeS000G034082P07LogY ^ 2) = N3.frac (9734122398009975756561) (1001700665665732706162449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G034082P07LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G034082P07LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1001700665665732706162449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9734122398009975756561 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1001700665665732706162449 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G034082P07LogY ^ 2) * q11EdgeS000G034082P07LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G034082P07LogY ^ 2) * q11EdgeS000G034082P07LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G034082P07LogY ^ 2) * q11EdgeS000G034082P07LogH6)) = q11EdgeS000G034082P07LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G034082P07LogY ^ 2) 5 0 q11EdgeS000G034082P07LogH6 q11EdgeS000G034082P07LogH5 q11EdgeS000G034082P07LogH6_exact hBridge32
theorem q11EdgeS000G034082P07LogH4_exact : hsum (q11EdgeS000G034082P07LogY ^ 2) 4 2 = q11EdgeS000G034082P07LogH4 := by
  have hBridge1 : q11EdgeS000G034082P07LogY = N3.frac (-98661656169) (1000849971607) := rfl
  have hInt2 : (1000849971607 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1000849971607 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1001700665665732706162449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-98661656169 : Int) * (-98661656169 : Int) * (1001700665665732706162449 : Int) = (9734122398009975756561 : Int) * 1000849971607 * 1000849971607 := rfl
  have hBridge6 : (q11EdgeS000G034082P07LogY * q11EdgeS000G034082P07LogY) = N3.frac (9734122398009975756561) (1001700665665732706162449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G034082P07LogY ^ 2) = (q11EdgeS000G034082P07LogY * q11EdgeS000G034082P07LogY) := pow_two q11EdgeS000G034082P07LogY
  have hBridge8 : (q11EdgeS000G034082P07LogY ^ 2) = N3.frac (9734122398009975756561) (1001700665665732706162449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G034082P07LogH4 = N3.frac (11106314423905149549595988) (99168365900907537910082451) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G034082P07LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1001700665665732706162449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (11018707322323059767786939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9734122398009975756561 : Int) * (1 : Int) * (11018707322323059767786939 : Int) = (9734122398009975756561 : Int) * 1001700665665732706162449 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G034082P07LogY ^ 2) * q11EdgeS000G034082P07LogH5) = N3.frac (9734122398009975756561) (11018707322323059767786939) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (11018707322323059767786939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (99168365900907537910082451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 11018707322323059767786939 + (9734122398009975756561 : Int) * 9) * (99168365900907537910082451 : Int) = (11106314423905149549595988 : Int) * 9 * 11018707322323059767786939 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G034082P07LogY ^ 2) * q11EdgeS000G034082P07LogH5)) = N3.frac (11106314423905149549595988) (99168365900907537910082451) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (99168365900907537910082451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (99168365900907537910082451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11106314423905149549595988 : Int) * 99168365900907537910082451 = (11106314423905149549595988 : Int) * 99168365900907537910082451 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G034082P07LogY ^ 2) * q11EdgeS000G034082P07LogH5)) = q11EdgeS000G034082P07LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G034082P07LogY ^ 2) 4 1 q11EdgeS000G034082P07LogH5 q11EdgeS000G034082P07LogH4 q11EdgeS000G034082P07LogH5_exact hBridge32
theorem q11EdgeS000G034082P07LogH3_exact : hsum (q11EdgeS000G034082P07LogY ^ 2) 3 3 = q11EdgeS000G034082P07LogH3 := by
  have hBridge1 : q11EdgeS000G034082P07LogY = N3.frac (-98661656169) (1000849971607) := rfl
  have hInt2 : (1000849971607 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1000849971607 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1001700665665732706162449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-98661656169 : Int) * (-98661656169 : Int) * (1001700665665732706162449 : Int) = (9734122398009975756561 : Int) * 1000849971607 * 1000849971607 := rfl
  have hBridge6 : (q11EdgeS000G034082P07LogY * q11EdgeS000G034082P07LogY) = N3.frac (9734122398009975756561) (1001700665665732706162449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G034082P07LogY ^ 2) = (q11EdgeS000G034082P07LogY * q11EdgeS000G034082P07LogY) := pow_two q11EdgeS000G034082P07LogY
  have hBridge8 : (q11EdgeS000G034082P07LogY ^ 2) = N3.frac (9734122398009975756561) (1001700665665732706162449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G034082P07LogH3 = N3.frac (11121532189319284895799124372005713384433635780375) (77262125216828245108303316020789169877009081175277) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G034082P07LogH4 = N3.frac (11106314423905149549595988) (99168365900907537910082451) := rfl
  have hInt19 : (1001700665665732706162449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (99168365900907537910082451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (11037446459546892158329045145827024268144154453611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9734122398009975756561 : Int) * (11106314423905149549595988 : Int) * (11037446459546892158329045145827024268144154453611 : Int) = (12012247110341819638582746596955588041354475252 : Int) * 1001700665665732706162449 * 99168365900907537910082451 := rfl
  have hBridge23 : ((q11EdgeS000G034082P07LogY ^ 2) * q11EdgeS000G034082P07LogH4) = N3.frac (12012247110341819638582746596955588041354475252) (11037446459546892158329045145827024268144154453611) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (11037446459546892158329045145827024268144154453611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (77262125216828245108303316020789169877009081175277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 11037446459546892158329045145827024268144154453611 + (12012247110341819638582746596955588041354475252 : Int) * 7) * (77262125216828245108303316020789169877009081175277 : Int) = (11121532189319284895799124372005713384433635780375 : Int) * 7 * 11037446459546892158329045145827024268144154453611 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G034082P07LogY ^ 2) * q11EdgeS000G034082P07LogH4)) = N3.frac (11121532189319284895799124372005713384433635780375) (77262125216828245108303316020789169877009081175277) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (77262125216828245108303316020789169877009081175277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (77262125216828245108303316020789169877009081175277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11121532189319284895799124372005713384433635780375 : Int) * 77262125216828245108303316020789169877009081175277 = (11121532189319284895799124372005713384433635780375 : Int) * 77262125216828245108303316020789169877009081175277 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G034082P07LogY ^ 2) * q11EdgeS000G034082P07LogH4)) = q11EdgeS000G034082P07LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G034082P07LogY ^ 2) 3 2 q11EdgeS000G034082P07LogH4 q11EdgeS000G034082P07LogH3 q11EdgeS000G034082P07LogH4_exact hBridge32
theorem q11EdgeS000G034082P07LogH2_exact : hsum (q11EdgeS000G034082P07LogY ^ 2) 2 4 = q11EdgeS000G034082P07LogH2 := by
  have hBridge1 : q11EdgeS000G034082P07LogY = N3.frac (-98661656169) (1000849971607) := rfl
  have hInt2 : (1000849971607 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1000849971607 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1001700665665732706162449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-98661656169 : Int) * (-98661656169 : Int) * (1001700665665732706162449 : Int) = (9734122398009975756561 : Int) * 1000849971607 * 1000849971607 := rfl
  have hBridge6 : (q11EdgeS000G034082P07LogY * q11EdgeS000G034082P07LogY) = N3.frac (9734122398009975756561) (1001700665665732706162449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G034082P07LogY ^ 2) = (q11EdgeS000G034082P07LogY * q11EdgeS000G034082P07LogY) := pow_two q11EdgeS000G034082P07LogY
  have hBridge8 : (q11EdgeS000G034082P07LogY ^ 2) = N3.frac (9734122398009975756561) (1001700665665732706162449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G034082P07LogH2 = N3.frac (77934814038367254886107724648303984499268236174261808842429341538711025248) (386967611302230230101157440061301132617449282631450375569730328687022866865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G034082P07LogH3 = N3.frac (11121532189319284895799124372005713384433635780375) (77262125216828245108303316020789169877009081175277) := rfl
  have hInt19 : (1001700665665732706162449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (77262125216828245108303316020789169877009081175277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (77393522260446046020231488012260226523489856526290075113946065737404573373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9734122398009975756561 : Int) * (11121532189319284895799124372005713384433635780375 : Int) * (77393522260446046020231488012260226523489856526290075113946065737404573373 : Int) = (108258355584241773175247327208751595155675929594346745696655160261290375 : Int) * 1001700665665732706162449 * 77262125216828245108303316020789169877009081175277 := rfl
  have hBridge23 : ((q11EdgeS000G034082P07LogY ^ 2) * q11EdgeS000G034082P07LogH3) = N3.frac (108258355584241773175247327208751595155675929594346745696655160261290375) (77393522260446046020231488012260226523489856526290075113946065737404573373) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (77393522260446046020231488012260226523489856526290075113946065737404573373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (386967611302230230101157440061301132617449282631450375569730328687022866865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 77393522260446046020231488012260226523489856526290075113946065737404573373 + (108258355584241773175247327208751595155675929594346745696655160261290375 : Int) * 5) * (386967611302230230101157440061301132617449282631450375569730328687022866865 : Int) = (77934814038367254886107724648303984499268236174261808842429341538711025248 : Int) * 5 * 77393522260446046020231488012260226523489856526290075113946065737404573373 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G034082P07LogY ^ 2) * q11EdgeS000G034082P07LogH3)) = N3.frac (77934814038367254886107724648303984499268236174261808842429341538711025248) (386967611302230230101157440061301132617449282631450375569730328687022866865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (386967611302230230101157440061301132617449282631450375569730328687022866865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (386967611302230230101157440061301132617449282631450375569730328687022866865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (77934814038367254886107724648303984499268236174261808842429341538711025248 : Int) * 386967611302230230101157440061301132617449282631450375569730328687022866865 = (77934814038367254886107724648303984499268236174261808842429341538711025248 : Int) * 386967611302230230101157440061301132617449282631450375569730328687022866865 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G034082P07LogY ^ 2) * q11EdgeS000G034082P07LogH3)) = q11EdgeS000G034082P07LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G034082P07LogY ^ 2) 2 3 q11EdgeS000G034082P07LogH3 q11EdgeS000G034082P07LogH2 q11EdgeS000G034082P07LogH3_exact hBridge32
theorem q11EdgeS000G034082P07LogH1_exact : hsum (q11EdgeS000G034082P07LogY ^ 2) 1 5 = q11EdgeS000G034082P07LogH1 := by
  have hBridge1 : q11EdgeS000G034082P07LogY = N3.frac (-98661656169) (1000849971607) := rfl
  have hInt2 : (1000849971607 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1000849971607 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1001700665665732706162449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-98661656169 : Int) * (-98661656169 : Int) * (1001700665665732706162449 : Int) = (9734122398009975756561 : Int) * 1000849971607 * 1000849971607 := rfl
  have hBridge6 : (q11EdgeS000G034082P07LogY * q11EdgeS000G034082P07LogY) = N3.frac (9734122398009975756561) (1001700665665732706162449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G034082P07LogY ^ 2) = (q11EdgeS000G034082P07LogY * q11EdgeS000G034082P07LogY) := pow_two q11EdgeS000G034082P07LogY
  have hBridge8 : (q11EdgeS000G034082P07LogY ^ 2) = N3.frac (9734122398009975756561) (1001700665665732706162449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G034082P07LogH1 = N3.frac (389901594889269371502492170483550770671904525451228652725192302451358479178590649664941166707308769) (1162877141497567597634654524163355540785693612683483417677794705590226184230655742895377093168057155) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G034082P07LogH2 = N3.frac (77934814038367254886107724648303984499268236174261808842429341538711025248) (386967611302230230101157440061301132617449282631450375569730328687022866865) := rfl
  have hInt19 : (1001700665665732706162449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (386967611302230230101157440061301132617449282631450375569730328687022866865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (387625713832522532544884841387785180261897870894494472559264901863408728076885247631792364389352385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9734122398009975756561 : Int) * (77934814038367254886107724648303984499268236174261808842429341538711025248 : Int) * (387625713832522532544884841387785180261897870894494472559264901863408728076885247631792364389352385 : Int) = (758627018915612985869109698588530136668884852244726721975800195983250367235134011049600772652128 : Int) * 1001700665665732706162449 * 386967611302230230101157440061301132617449282631450375569730328687022866865 := rfl
  have hBridge23 : ((q11EdgeS000G034082P07LogY ^ 2) * q11EdgeS000G034082P07LogH2) = N3.frac (758627018915612985869109698588530136668884852244726721975800195983250367235134011049600772652128) (387625713832522532544884841387785180261897870894494472559264901863408728076885247631792364389352385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (387625713832522532544884841387785180261897870894494472559264901863408728076885247631792364389352385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1162877141497567597634654524163355540785693612683483417677794705590226184230655742895377093168057155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 387625713832522532544884841387785180261897870894494472559264901863408728076885247631792364389352385 + (758627018915612985869109698588530136668884852244726721975800195983250367235134011049600772652128 : Int) * 3) * (1162877141497567597634654524163355540785693612683483417677794705590226184230655742895377093168057155 : Int) = (389901594889269371502492170483550770671904525451228652725192302451358479178590649664941166707308769 : Int) * 3 * 387625713832522532544884841387785180261897870894494472559264901863408728076885247631792364389352385 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G034082P07LogY ^ 2) * q11EdgeS000G034082P07LogH2)) = N3.frac (389901594889269371502492170483550770671904525451228652725192302451358479178590649664941166707308769) (1162877141497567597634654524163355540785693612683483417677794705590226184230655742895377093168057155) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1162877141497567597634654524163355540785693612683483417677794705590226184230655742895377093168057155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1162877141497567597634654524163355540785693612683483417677794705590226184230655742895377093168057155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (389901594889269371502492170483550770671904525451228652725192302451358479178590649664941166707308769 : Int) * 1162877141497567597634654524163355540785693612683483417677794705590226184230655742895377093168057155 = (389901594889269371502492170483550770671904525451228652725192302451358479178590649664941166707308769 : Int) * 1162877141497567597634654524163355540785693612683483417677794705590226184230655742895377093168057155 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G034082P07LogY ^ 2) * q11EdgeS000G034082P07LogH2)) = q11EdgeS000G034082P07LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G034082P07LogY ^ 2) 1 4 q11EdgeS000G034082P07LogH2 q11EdgeS000G034082P07LogH1 q11EdgeS000G034082P07LogH2_exact hBridge32
theorem q11EdgeS000G034082P07LogH0_exact : hsum (q11EdgeS000G034082P07LogY ^ 2) 0 6 = q11EdgeS000G034082P07LogH0 := by
  have hBridge1 : q11EdgeS000G034082P07LogY = N3.frac (-98661656169) (1000849971607) := rfl
  have hInt2 : (1000849971607 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1000849971607 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1001700665665732706162449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-98661656169 : Int) * (-98661656169 : Int) * (1001700665665732706162449 : Int) = (9734122398009975756561 : Int) * 1000849971607 * 1000849971607 := rfl
  have hBridge6 : (q11EdgeS000G034082P07LogY * q11EdgeS000G034082P07LogY) = N3.frac (9734122398009975756561) (1001700665665732706162449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G034082P07LogY ^ 2) = (q11EdgeS000G034082P07LogY * q11EdgeS000G034082P07LogY) := pow_two q11EdgeS000G034082P07LogY
  have hBridge8 : (q11EdgeS000G034082P07LogY ^ 2) = N3.frac (9734122398009975756561) (1001700665665732706162449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G034082P07LogH0 = N3.frac (389550052191136451219701938264197585543698025692373121950388661660887127610998583224477597580079088437408052820362717118668) (388284935575192634925571553950022642750342992438154631036035397055598163142551682650907962975491756941434663656289715590865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G034082P07LogH1 = N3.frac (389901594889269371502492170483550770671904525451228652725192302451358479178590649664941166707308769) (1162877141497567597634654524163355540785693612683483417677794705590226184230655742895377093168057155) := rfl
  have hInt19 : (1001700665665732706162449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1162877141497567597634654524163355540785693612683483417677794705590226184230655742895377093168057155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (388284935575192634925571553950022642750342992438154631036035397055598163142551682650907962975491756941434663656289715590865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9734122398009975756561 : Int) * (389901594889269371502492170483550770671904525451228652725192302451358479178590649664941166707308769 : Int) * (388284935575192634925571553950022642750342992438154631036035397055598163142551682650907962975491756941434663656289715590865 : Int) = (1265116615943816294130384314174942793355033254218490914353264605288964468446900573569634604587331495973389164073001527803 : Int) * 1001700665665732706162449 * 1162877141497567597634654524163355540785693612683483417677794705590226184230655742895377093168057155 := rfl
  have hBridge23 : ((q11EdgeS000G034082P07LogY ^ 2) * q11EdgeS000G034082P07LogH1) = N3.frac (1265116615943816294130384314174942793355033254218490914353264605288964468446900573569634604587331495973389164073001527803) (388284935575192634925571553950022642750342992438154631036035397055598163142551682650907962975491756941434663656289715590865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (388284935575192634925571553950022642750342992438154631036035397055598163142551682650907962975491756941434663656289715590865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (388284935575192634925571553950022642750342992438154631036035397055598163142551682650907962975491756941434663656289715590865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 388284935575192634925571553950022642750342992438154631036035397055598163142551682650907962975491756941434663656289715590865 + (1265116615943816294130384314174942793355033254218490914353264605288964468446900573569634604587331495973389164073001527803 : Int) * 1) * (388284935575192634925571553950022642750342992438154631036035397055598163142551682650907962975491756941434663656289715590865 : Int) = (389550052191136451219701938264197585543698025692373121950388661660887127610998583224477597580079088437408052820362717118668 : Int) * 1 * 388284935575192634925571553950022642750342992438154631036035397055598163142551682650907962975491756941434663656289715590865 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G034082P07LogY ^ 2) * q11EdgeS000G034082P07LogH1)) = N3.frac (389550052191136451219701938264197585543698025692373121950388661660887127610998583224477597580079088437408052820362717118668) (388284935575192634925571553950022642750342992438154631036035397055598163142551682650907962975491756941434663656289715590865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (388284935575192634925571553950022642750342992438154631036035397055598163142551682650907962975491756941434663656289715590865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (388284935575192634925571553950022642750342992438154631036035397055598163142551682650907962975491756941434663656289715590865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (389550052191136451219701938264197585543698025692373121950388661660887127610998583224477597580079088437408052820362717118668 : Int) * 388284935575192634925571553950022642750342992438154631036035397055598163142551682650907962975491756941434663656289715590865 = (389550052191136451219701938264197585543698025692373121950388661660887127610998583224477597580079088437408052820362717118668 : Int) * 388284935575192634925571553950022642750342992438154631036035397055598163142551682650907962975491756941434663656289715590865 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G034082P07LogY ^ 2) * q11EdgeS000G034082P07LogH1)) = q11EdgeS000G034082P07LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G034082P07LogY ^ 2) 0 5 q11EdgeS000G034082P07LogH1 q11EdgeS000G034082P07LogH0 q11EdgeS000G034082P07LogH1_exact hBridge32
theorem q11EdgeS000G034082P07LogP0_exact : (q11EdgeS000G034082P07LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G034082P07LogP0 := by
  have hBridge1 : q11EdgeS000G034082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G034082P07LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G034082P07LogP1_exact : (q11EdgeS000G034082P07LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G034082P07LogP1 := by
  have hBridge1 : q11EdgeS000G034082P07LogP1 = N3.frac (9734122398009975756561) (1001700665665732706162449) := rfl
  have hBridge2 : q11EdgeS000G034082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G034082P07LogY = N3.frac (-98661656169) (1000849971607) := rfl
  have hInt4 : (1000849971607 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1000849971607 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1001700665665732706162449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-98661656169 : Int) * (-98661656169 : Int) * (1001700665665732706162449 : Int) = (9734122398009975756561 : Int) * 1000849971607 * 1000849971607 := rfl
  have hBridge8 : (q11EdgeS000G034082P07LogY * q11EdgeS000G034082P07LogY) = N3.frac (9734122398009975756561) (1001700665665732706162449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G034082P07LogY ^ 2) = (q11EdgeS000G034082P07LogY * q11EdgeS000G034082P07LogY) := pow_two q11EdgeS000G034082P07LogY
  have hBridge10 : (q11EdgeS000G034082P07LogY ^ 2) = N3.frac (9734122398009975756561) (1001700665665732706162449) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1001700665665732706162449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1001700665665732706162449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (9734122398009975756561 : Int) * (1001700665665732706162449 : Int) = (9734122398009975756561 : Int) * 1 * 1001700665665732706162449 := rfl
  have hBridge15 : (q11EdgeS000G034082P07LogP0 * (q11EdgeS000G034082P07LogY ^ 2)) = N3.frac (9734122398009975756561) (1001700665665732706162449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1001700665665732706162449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1001700665665732706162449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9734122398009975756561 : Int) * 1001700665665732706162449 = (9734122398009975756561 : Int) * 1001700665665732706162449 := rfl
  have hBridge19 : (q11EdgeS000G034082P07LogP0 * (q11EdgeS000G034082P07LogY ^ 2)) = q11EdgeS000G034082P07LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G034082P07LogY ^ 2) 0 q11EdgeS000G034082P07LogP0 q11EdgeS000G034082P07LogP1 q11EdgeS000G034082P07LogP0_exact hBridge19
theorem q11EdgeS000G034082P07LogP2_exact : (q11EdgeS000G034082P07LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G034082P07LogP2 := by
  have hBridge1 : q11EdgeS000G034082P07LogP2 = N3.frac (94753138859439480874754950622274964334546721) (1003404223595172014393549558711547660740377677601) := rfl
  have hBridge2 : q11EdgeS000G034082P07LogP1 = N3.frac (9734122398009975756561) (1001700665665732706162449) := rfl
  have hBridge3 : q11EdgeS000G034082P07LogY = N3.frac (-98661656169) (1000849971607) := rfl
  have hInt4 : (1000849971607 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1000849971607 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1001700665665732706162449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-98661656169 : Int) * (-98661656169 : Int) * (1001700665665732706162449 : Int) = (9734122398009975756561 : Int) * 1000849971607 * 1000849971607 := rfl
  have hBridge8 : (q11EdgeS000G034082P07LogY * q11EdgeS000G034082P07LogY) = N3.frac (9734122398009975756561) (1001700665665732706162449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G034082P07LogY ^ 2) = (q11EdgeS000G034082P07LogY * q11EdgeS000G034082P07LogY) := pow_two q11EdgeS000G034082P07LogY
  have hBridge10 : (q11EdgeS000G034082P07LogY ^ 2) = N3.frac (9734122398009975756561) (1001700665665732706162449) := hBridge9.trans hBridge8
  have hInt11 : (1001700665665732706162449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1001700665665732706162449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1003404223595172014393549558711547660740377677601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9734122398009975756561 : Int) * (9734122398009975756561 : Int) * (1003404223595172014393549558711547660740377677601 : Int) = (94753138859439480874754950622274964334546721 : Int) * 1001700665665732706162449 * 1001700665665732706162449 := rfl
  have hBridge15 : (q11EdgeS000G034082P07LogP1 * (q11EdgeS000G034082P07LogY ^ 2)) = N3.frac (94753138859439480874754950622274964334546721) (1003404223595172014393549558711547660740377677601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1003404223595172014393549558711547660740377677601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1003404223595172014393549558711547660740377677601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (94753138859439480874754950622274964334546721 : Int) * 1003404223595172014393549558711547660740377677601 = (94753138859439480874754950622274964334546721 : Int) * 1003404223595172014393549558711547660740377677601 := rfl
  have hBridge19 : (q11EdgeS000G034082P07LogP1 * (q11EdgeS000G034082P07LogY ^ 2)) = q11EdgeS000G034082P07LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G034082P07LogY ^ 2) 1 q11EdgeS000G034082P07LogP1 q11EdgeS000G034082P07LogP2 q11EdgeS000G034082P07LogP1_exact hBridge19
theorem q11EdgeS000G034082P07LogP3_exact : (q11EdgeS000G034082P07LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G034082P07LogP3 := by
  have hBridge1 : q11EdgeS000G034082P07LogP3 = N3.frac (922338651253419258755097195071789538761499792571763353450976786481) (1005110678707091506756253091068314630175192941899871105375922931654604849) := rfl
  have hBridge2 : q11EdgeS000G034082P07LogP2 = N3.frac (94753138859439480874754950622274964334546721) (1003404223595172014393549558711547660740377677601) := rfl
  have hBridge3 : q11EdgeS000G034082P07LogY = N3.frac (-98661656169) (1000849971607) := rfl
  have hInt4 : (1000849971607 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1000849971607 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1001700665665732706162449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-98661656169 : Int) * (-98661656169 : Int) * (1001700665665732706162449 : Int) = (9734122398009975756561 : Int) * 1000849971607 * 1000849971607 := rfl
  have hBridge8 : (q11EdgeS000G034082P07LogY * q11EdgeS000G034082P07LogY) = N3.frac (9734122398009975756561) (1001700665665732706162449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G034082P07LogY ^ 2) = (q11EdgeS000G034082P07LogY * q11EdgeS000G034082P07LogY) := pow_two q11EdgeS000G034082P07LogY
  have hBridge10 : (q11EdgeS000G034082P07LogY ^ 2) = N3.frac (9734122398009975756561) (1001700665665732706162449) := hBridge9.trans hBridge8
  have hInt11 : (1003404223595172014393549558711547660740377677601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1001700665665732706162449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1005110678707091506756253091068314630175192941899871105375922931654604849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (94753138859439480874754950622274964334546721 : Int) * (9734122398009975756561 : Int) * (1005110678707091506756253091068314630175192941899871105375922931654604849 : Int) = (922338651253419258755097195071789538761499792571763353450976786481 : Int) * 1003404223595172014393549558711547660740377677601 * 1001700665665732706162449 := rfl
  have hBridge15 : (q11EdgeS000G034082P07LogP2 * (q11EdgeS000G034082P07LogY ^ 2)) = N3.frac (922338651253419258755097195071789538761499792571763353450976786481) (1005110678707091506756253091068314630175192941899871105375922931654604849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1005110678707091506756253091068314630175192941899871105375922931654604849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1005110678707091506756253091068314630175192941899871105375922931654604849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (922338651253419258755097195071789538761499792571763353450976786481 : Int) * 1005110678707091506756253091068314630175192941899871105375922931654604849 = (922338651253419258755097195071789538761499792571763353450976786481 : Int) * 1005110678707091506756253091068314630175192941899871105375922931654604849 := rfl
  have hBridge19 : (q11EdgeS000G034082P07LogP2 * (q11EdgeS000G034082P07LogY ^ 2)) = q11EdgeS000G034082P07LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G034082P07LogY ^ 2) 2 q11EdgeS000G034082P07LogP2 q11EdgeS000G034082P07LogP3 q11EdgeS000G034082P07LogP2_exact hBridge19
theorem q11EdgeS000G034082P07LogP4_exact : (q11EdgeS000G034082P07LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G034082P07LogP4 := by
  have hBridge1 : q11EdgeS000G034082P07LogP4 = N3.frac (8978157323716220206584254391259491684736334412302466876552691639599293645107596531851841) (1006820035928629954662038549059182286394539924401284344309778965878983709290611032809850297115201) := rfl
  have hBridge2 : q11EdgeS000G034082P07LogP3 = N3.frac (922338651253419258755097195071789538761499792571763353450976786481) (1005110678707091506756253091068314630175192941899871105375922931654604849) := rfl
  have hBridge3 : q11EdgeS000G034082P07LogY = N3.frac (-98661656169) (1000849971607) := rfl
  have hInt4 : (1000849971607 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1000849971607 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1001700665665732706162449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-98661656169 : Int) * (-98661656169 : Int) * (1001700665665732706162449 : Int) = (9734122398009975756561 : Int) * 1000849971607 * 1000849971607 := rfl
  have hBridge8 : (q11EdgeS000G034082P07LogY * q11EdgeS000G034082P07LogY) = N3.frac (9734122398009975756561) (1001700665665732706162449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G034082P07LogY ^ 2) = (q11EdgeS000G034082P07LogY * q11EdgeS000G034082P07LogY) := pow_two q11EdgeS000G034082P07LogY
  have hBridge10 : (q11EdgeS000G034082P07LogY ^ 2) = N3.frac (9734122398009975756561) (1001700665665732706162449) := hBridge9.trans hBridge8
  have hInt11 : (1005110678707091506756253091068314630175192941899871105375922931654604849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1001700665665732706162449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1006820035928629954662038549059182286394539924401284344309778965878983709290611032809850297115201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (922338651253419258755097195071789538761499792571763353450976786481 : Int) * (9734122398009975756561 : Int) * (1006820035928629954662038549059182286394539924401284344309778965878983709290611032809850297115201 : Int) = (8978157323716220206584254391259491684736334412302466876552691639599293645107596531851841 : Int) * 1005110678707091506756253091068314630175192941899871105375922931654604849 * 1001700665665732706162449 := rfl
  have hBridge15 : (q11EdgeS000G034082P07LogP3 * (q11EdgeS000G034082P07LogY ^ 2)) = N3.frac (8978157323716220206584254391259491684736334412302466876552691639599293645107596531851841) (1006820035928629954662038549059182286394539924401284344309778965878983709290611032809850297115201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1006820035928629954662038549059182286394539924401284344309778965878983709290611032809850297115201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1006820035928629954662038549059182286394539924401284344309778965878983709290611032809850297115201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8978157323716220206584254391259491684736334412302466876552691639599293645107596531851841 : Int) * 1006820035928629954662038549059182286394539924401284344309778965878983709290611032809850297115201 = (8978157323716220206584254391259491684736334412302466876552691639599293645107596531851841 : Int) * 1006820035928629954662038549059182286394539924401284344309778965878983709290611032809850297115201 := rfl
  have hBridge19 : (q11EdgeS000G034082P07LogP3 * (q11EdgeS000G034082P07LogY ^ 2)) = q11EdgeS000G034082P07LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G034082P07LogY ^ 2) 3 q11EdgeS000G034082P07LogP3 q11EdgeS000G034082P07LogP4 q11EdgeS000G034082P07LogP3_exact hBridge19
theorem q11EdgeS000G034082P07LogP5_exact : (q11EdgeS000G034082P07LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G034082P07LogP5 := by
  have hBridge1 : q11EdgeS000G034082P07LogP5 = N3.frac (87394482297643359620639730028716827089629607462439143005273273129271083706506861021637273607288279848335678801) (1008532300195305545261224815454604266884007772566635405288403628715839384785848526365994709027251316730999126379973287249) := rfl
  have hBridge2 : q11EdgeS000G034082P07LogP4 = N3.frac (8978157323716220206584254391259491684736334412302466876552691639599293645107596531851841) (1006820035928629954662038549059182286394539924401284344309778965878983709290611032809850297115201) := rfl
  have hBridge3 : q11EdgeS000G034082P07LogY = N3.frac (-98661656169) (1000849971607) := rfl
  have hInt4 : (1000849971607 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1000849971607 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1001700665665732706162449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-98661656169 : Int) * (-98661656169 : Int) * (1001700665665732706162449 : Int) = (9734122398009975756561 : Int) * 1000849971607 * 1000849971607 := rfl
  have hBridge8 : (q11EdgeS000G034082P07LogY * q11EdgeS000G034082P07LogY) = N3.frac (9734122398009975756561) (1001700665665732706162449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G034082P07LogY ^ 2) = (q11EdgeS000G034082P07LogY * q11EdgeS000G034082P07LogY) := pow_two q11EdgeS000G034082P07LogY
  have hBridge10 : (q11EdgeS000G034082P07LogY ^ 2) = N3.frac (9734122398009975756561) (1001700665665732706162449) := hBridge9.trans hBridge8
  have hInt11 : (1006820035928629954662038549059182286394539924401284344309778965878983709290611032809850297115201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1001700665665732706162449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1008532300195305545261224815454604266884007772566635405288403628715839384785848526365994709027251316730999126379973287249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8978157323716220206584254391259491684736334412302466876552691639599293645107596531851841 : Int) * (9734122398009975756561 : Int) * (1008532300195305545261224815454604266884007772566635405288403628715839384785848526365994709027251316730999126379973287249 : Int) = (87394482297643359620639730028716827089629607462439143005273273129271083706506861021637273607288279848335678801 : Int) * 1006820035928629954662038549059182286394539924401284344309778965878983709290611032809850297115201 * 1001700665665732706162449 := rfl
  have hBridge15 : (q11EdgeS000G034082P07LogP4 * (q11EdgeS000G034082P07LogY ^ 2)) = N3.frac (87394482297643359620639730028716827089629607462439143005273273129271083706506861021637273607288279848335678801) (1008532300195305545261224815454604266884007772566635405288403628715839384785848526365994709027251316730999126379973287249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1008532300195305545261224815454604266884007772566635405288403628715839384785848526365994709027251316730999126379973287249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1008532300195305545261224815454604266884007772566635405288403628715839384785848526365994709027251316730999126379973287249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (87394482297643359620639730028716827089629607462439143005273273129271083706506861021637273607288279848335678801 : Int) * 1008532300195305545261224815454604266884007772566635405288403628715839384785848526365994709027251316730999126379973287249 = (87394482297643359620639730028716827089629607462439143005273273129271083706506861021637273607288279848335678801 : Int) * 1008532300195305545261224815454604266884007772566635405288403628715839384785848526365994709027251316730999126379973287249 := rfl
  have hBridge19 : (q11EdgeS000G034082P07LogP4 * (q11EdgeS000G034082P07LogY ^ 2)) = q11EdgeS000G034082P07LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G034082P07LogY ^ 2) 4 q11EdgeS000G034082P07LogP4 q11EdgeS000G034082P07LogP5 q11EdgeS000G034082P07LogP4_exact hBridge19
theorem q11EdgeS000G034082P07LogP6_exact : (q11EdgeS000G034082P07LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G034082P07LogP6 := by
  have hBridge1 : q11EdgeS000G034082P07LogP6 = N3.frac (850708587595976555579413893260779329030507956130327280731258881920307277433258565225825313669587214109726432234463323530729464363361) (1010247476451030132027616649133367235238633092442789133396797363996802420892086291226204495601901458373591572325397356159768998394292346334312801) := rfl
  have hBridge2 : q11EdgeS000G034082P07LogP5 = N3.frac (87394482297643359620639730028716827089629607462439143005273273129271083706506861021637273607288279848335678801) (1008532300195305545261224815454604266884007772566635405288403628715839384785848526365994709027251316730999126379973287249) := rfl
  have hBridge3 : q11EdgeS000G034082P07LogY = N3.frac (-98661656169) (1000849971607) := rfl
  have hInt4 : (1000849971607 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1000849971607 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1001700665665732706162449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-98661656169 : Int) * (-98661656169 : Int) * (1001700665665732706162449 : Int) = (9734122398009975756561 : Int) * 1000849971607 * 1000849971607 := rfl
  have hBridge8 : (q11EdgeS000G034082P07LogY * q11EdgeS000G034082P07LogY) = N3.frac (9734122398009975756561) (1001700665665732706162449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G034082P07LogY ^ 2) = (q11EdgeS000G034082P07LogY * q11EdgeS000G034082P07LogY) := pow_two q11EdgeS000G034082P07LogY
  have hBridge10 : (q11EdgeS000G034082P07LogY ^ 2) = N3.frac (9734122398009975756561) (1001700665665732706162449) := hBridge9.trans hBridge8
  have hInt11 : (1008532300195305545261224815454604266884007772566635405288403628715839384785848526365994709027251316730999126379973287249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1001700665665732706162449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1010247476451030132027616649133367235238633092442789133396797363996802420892086291226204495601901458373591572325397356159768998394292346334312801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (87394482297643359620639730028716827089629607462439143005273273129271083706506861021637273607288279848335678801 : Int) * (9734122398009975756561 : Int) * (1010247476451030132027616649133367235238633092442789133396797363996802420892086291226204495601901458373591572325397356159768998394292346334312801 : Int) = (850708587595976555579413893260779329030507956130327280731258881920307277433258565225825313669587214109726432234463323530729464363361 : Int) * 1008532300195305545261224815454604266884007772566635405288403628715839384785848526365994709027251316730999126379973287249 * 1001700665665732706162449 := rfl
  have hBridge15 : (q11EdgeS000G034082P07LogP5 * (q11EdgeS000G034082P07LogY ^ 2)) = N3.frac (850708587595976555579413893260779329030507956130327280731258881920307277433258565225825313669587214109726432234463323530729464363361) (1010247476451030132027616649133367235238633092442789133396797363996802420892086291226204495601901458373591572325397356159768998394292346334312801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1010247476451030132027616649133367235238633092442789133396797363996802420892086291226204495601901458373591572325397356159768998394292346334312801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1010247476451030132027616649133367235238633092442789133396797363996802420892086291226204495601901458373591572325397356159768998394292346334312801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (850708587595976555579413893260779329030507956130327280731258881920307277433258565225825313669587214109726432234463323530729464363361 : Int) * 1010247476451030132027616649133367235238633092442789133396797363996802420892086291226204495601901458373591572325397356159768998394292346334312801 = (850708587595976555579413893260779329030507956130327280731258881920307277433258565225825313669587214109726432234463323530729464363361 : Int) * 1010247476451030132027616649133367235238633092442789133396797363996802420892086291226204495601901458373591572325397356159768998394292346334312801 := rfl
  have hBridge19 : (q11EdgeS000G034082P07LogP5 * (q11EdgeS000G034082P07LogY ^ 2)) = q11EdgeS000G034082P07LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G034082P07LogY ^ 2) 5 q11EdgeS000G034082P07LogP5 q11EdgeS000G034082P07LogP6 q11EdgeS000G034082P07LogP5_exact hBridge19
def q11EdgeS000G034082P07LogPositive : QI := ⟨((544642060965 : Rat) / 1099511627776), ((544642060967 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G034082P07LogPositive_exact : logPos q11EdgeS000G034082P07LogArgument q11EdgeS000G034082P07LogK = q11EdgeS000G034082P07LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G034082P07LogArgument q11EdgeS000G034082P07LogK q11EdgeS000G034082P07LogDown q11EdgeS000G034082P07LogUp q11EdgeS000G034082P07LogY q11EdgeS000G034082P07LogH0 q11EdgeS000G034082P07LogP6 q11EdgeS000G034082P07LogPositive
    q11EdgeS000G034082P07LogDown_exact q11EdgeS000G034082P07LogUp_exact q11EdgeS000G034082P07LogY_exact q11EdgeS000G034082P07LogH0_exact q11EdgeS000G034082P07LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G034082P07LogDown = N3.frac (451094157719) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G034082P07LogUp = N3.frac (902188315439) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G034082P07LogY = N3.frac (-98661656169) (1000849971607) := rfl
  have hBridge7 : q11EdgeS000G034082P07LogH0 = N3.frac (389550052191136451219701938264197585543698025692373121950388661660887127610998583224477597580079088437408052820362717118668) (388284935575192634925571553950022642750342992438154631036035397055598163142551682650907962975491756941434663656289715590865) := rfl
  have hBridge8 : q11EdgeS000G034082P07LogP6 = N3.frac (850708587595976555579413893260779329030507956130327280731258881920307277433258565225825313669587214109726432234463323530729464363361) (1010247476451030132027616649133367235238633092442789133396797363996802420892086291226204495601901458373591572325397356159768998394292346334312801) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (451094157719 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 451094157718 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G034082P07LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1000849971607 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1000849971606 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-98661656169 : Int) * 1 < (0 : Int) * 1000849971607 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 98661656168 rfl
  have hBridge16 : q11EdgeS000G034082P07LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G034082P07LogY) = N3.frac (98661656169) (1000849971607) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-98661656169) (1000849971607))
  have hInt18 : (1000849971607 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (388284935575192634925571553950022642750342992438154631036035397055598163142551682650907962975491756941434663656289715590865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (388614966745857372878813806329127030693687888371238478175891588136942392981624205474691309236791132171697428282243156656083340478570055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-98661656169 : Int) * (389550052191136451219701938264197585543698025692373121950388661660887127610998583224477597580079088437408052820362717118668 : Int) * (388614966745857372878813806329127030693687888371238478175891588136942392981624205474691309236791132171697428282243156656083340478570055 : Int) = (-38433653309897909619601073311685126867592299535625045123526352812702518259874368600839540077088909467238496784914417118228632587262892 : Int) * 1000849971607 * 388284935575192634925571553950022642750342992438154631036035397055598163142551682650907962975491756941434663656289715590865 := rfl
  have hBridge22 : (q11EdgeS000G034082P07LogY * q11EdgeS000G034082P07LogH0) = N3.frac (-38433653309897909619601073311685126867592299535625045123526352812702518259874368600839540077088909467238496784914417118228632587262892) (388614966745857372878813806329127030693687888371238478175891588136942392981624205474691309236791132171697428282243156656083340478570055) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (388614966745857372878813806329127030693687888371238478175891588136942392981624205474691309236791132171697428282243156656083340478570055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (388614966745857372878813806329127030693687888371238478175891588136942392981624205474691309236791132171697428282243156656083340478570055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-38433653309897909619601073311685126867592299535625045123526352812702518259874368600839540077088909467238496784914417118228632587262892 : Int) * (388614966745857372878813806329127030693687888371238478175891588136942392981624205474691309236791132171697428282243156656083340478570055 : Int) = (-76867306619795819239202146623370253735184599071250090247052705625405036519748737201679080154177818934476993569828834236457265174525784 : Int) * 1 * 388614966745857372878813806329127030693687888371238478175891588136942392981624205474691309236791132171697428282243156656083340478570055 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G034082P07LogY * q11EdgeS000G034082P07LogH0)) = N3.frac (-76867306619795819239202146623370253735184599071250090247052705625405036519748737201679080154177818934476993569828834236457265174525784) (388614966745857372878813806329127030693687888371238478175891588136942392981624205474691309236791132171697428282243156656083340478570055) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1000849971607 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1010247476451030132027616649133367235238633092442789133396797363996802420892086291226204495601901458373591572325397356159768998394292346334312801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1011106158122056908765741584625011078544890020440856110432072777220932146988633428184740702637538830988421017560488430877497668598606323419554377410706641207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (98661656169 : Int) * (850708587595976555579413893260779329030507956130327280731258881920307277433258565225825313669587214109726432234463323530729464363361 : Int) * (1011106158122056908765741584625011078544890020440856110432072777220932146988633428184740702637538830988421017560488430877497668598606323419554377410706641207 : Int) = (83932318169409857214361052111436676413790496079149285924948202698548727064948649407584636936525389390652414695767698818429837518775461463224009 : Int) * 1000849971607 * 1010247476451030132027616649133367235238633092442789133396797363996802420892086291226204495601901458373591572325397356159768998394292346334312801 := rfl
  have hBridge32 : ((-q11EdgeS000G034082P07LogY) * q11EdgeS000G034082P07LogP6) = N3.frac (83932318169409857214361052111436676413790496079149285924948202698548727064948649407584636936525389390652414695767698818429837518775461463224009) (1011106158122056908765741584625011078544890020440856110432072777220932146988633428184740702637538830988421017560488430877497668598606323419554377410706641207) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1000849971607 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1000849971607 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (1001700665665732706162449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-98661656169 : Int) * (-98661656169 : Int) * (1001700665665732706162449 : Int) = (9734122398009975756561 : Int) * 1000849971607 * 1000849971607 := rfl
  have hBridge37 : (q11EdgeS000G034082P07LogY * q11EdgeS000G034082P07LogY) = N3.frac (9734122398009975756561) (1001700665665732706162449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G034082P07LogY ^ 2) = (q11EdgeS000G034082P07LogY * q11EdgeS000G034082P07LogY) := pow_two q11EdgeS000G034082P07LogY
  have hBridge39 : (q11EdgeS000G034082P07LogY ^ 2) = N3.frac (9734122398009975756561) (1001700665665732706162449) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1001700665665732706162449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1001700665665732706162449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 1001700665665732706162449 - (9734122398009975756561 : Int) * 1) * (1001700665665732706162449 : Int) = (991966543267722730405888 : Int) * 1 * 1001700665665732706162449 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G034082P07LogY ^ 2)) = N3.frac (991966543267722730405888) (1001700665665732706162449) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (1011106158122056908765741584625011078544890020440856110432072777220932146988633428184740702637538830988421017560488430877497668598606323419554377410706641207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1001700665665732706162449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1001280636948023786284294008013668076883723667392238860523643982131176404535177511317796774394946640314997986606305235538051182776172769950484419535106473984 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (991966543267722730405888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (83932318169409857214361052111436676413790496079149285924948202698548727064948649407584636936525389390652414695767698818429837518775461463224009 : Int) * 1001700665665732706162449 * (1001280636948023786284294008013668076883723667392238860523643982131176404535177511317796774394946640314997986606305235538051182776172769950484419535106473984 : Int) = (83932318169409857214361052111436676413790496079149285924948202698548727064948649407584636936525389390652414695767698818429837518775461463224009 : Int) * 1011106158122056908765741584625011078544890020440856110432072777220932146988633428184740702637538830988421017560488430877497668598606323419554377410706641207 * (991966543267722730405888 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G034082P07LogY) * q11EdgeS000G034082P07LogP6) / ((1 : Rat) - (q11EdgeS000G034082P07LogY ^ 2))) = N3.frac (83932318169409857214361052111436676413790496079149285924948202698548727064948649407584636936525389390652414695767698818429837518775461463224009) (1001280636948023786284294008013668076883723667392238860523643982131176404535177511317796774394946640314997986606305235538051182776172769950484419535106473984) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (1001280636948023786284294008013668076883723667392238860523643982131176404535177511317796774394946640314997986606305235538051182776172769950484419535106473984 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (500640318474011893142147004006834038441861833696119430261821991065588202267588755658898387197473320157498993303152617769025591388086384975242209767553236992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (83932318169409857214361052111436676413790496079149285924948202698548727064948649407584636936525389390652414695767698818429837518775461463224009 : Int) * (500640318474011893142147004006834038441861833696119430261821991065588202267588755658898387197473320157498993303152617769025591388086384975242209767553236992 : Int) = (83932318169409857214361052111436676413790496079149285924948202698548727064948649407584636936525389390652414695767698818429837518775461463224009 : Int) * 1 * 1001280636948023786284294008013668076883723667392238860523643982131176404535177511317796774394946640314997986606305235538051182776172769950484419535106473984 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G034082P07LogY) * q11EdgeS000G034082P07LogP6) / ((1 : Rat) - (q11EdgeS000G034082P07LogY ^ 2)))) = N3.frac (83932318169409857214361052111436676413790496079149285924948202698548727064948649407584636936525389390652414695767698818429837518775461463224009) (500640318474011893142147004006834038441861833696119430261821991065588202267588755658898387197473320157498993303152617769025591388086384975242209767553236992) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS000G034082P07LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS000G034082P07LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS000G034082P07LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G034082P07LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((902188315439 : Int) * 549755813888 - (451094157719 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS000G034082P07LogUp - q11EdgeS000G034082P07LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (902188315438 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (451094157719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (902188315438 : Int) = (1 : Int) * 1099511627776 * (451094157719 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G034082P07LogUp - q11EdgeS000G034082P07LogDown) / q11EdgeS000G034082P07LogDown) = N3.frac (1) (902188315438) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (388614966745857372878813806329127030693687888371238478175891588136942392981624205474691309236791132171697428282243156656083340478570055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (500640318474011893142147004006834038441861833696119430261821991065588202267588755658898387197473320157498993303152617769025591388086384975242209767553236992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (192746522612494578859726596542631104800116805973005980650801466560251457873021670928675879071027228260637112421713757841074852684413258215468250760507996241920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-76867306619795819239202146623370253735184599071250090247052705625405036519748737201679080154177818934476993569828834236457265174525784 : Int) * 500640318474011893142147004006834038441861833696119430261821991065588202267588755658898387197473320157498993303152617769025591388086384975242209767553236992 - (83932318169409857214361052111436676413790496079149285924948202698548727064948649407584636936525389390652414695767698818429837518775461463224009 : Int) * 388614966745857372878813806329127030693687888371238478175891588136942392981624205474691309236791132171697428282243156656083340478570055) * (192746522612494578859726596542631104800116805973005980650801466560251457873021670928675879071027228260637112421713757841074852684413258215468250760507996241920 : Int) = (-38124898219001813634376507586410089406039978733915202429082489254855389300738655452053165848308688797117318225264969285479159065535657512579652450177461951561 : Int) * 388614966745857372878813806329127030693687888371238478175891588136942392981624205474691309236791132171697428282243156656083340478570055 * 500640318474011893142147004006834038441861833696119430261821991065588202267588755658898387197473320157498993303152617769025591388086384975242209767553236992 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G034082P07LogY * q11EdgeS000G034082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS000G034082P07LogY) * q11EdgeS000G034082P07LogP6) / ((1 : Rat) - (q11EdgeS000G034082P07LogY ^ 2))))) = N3.frac (-38124898219001813634376507586410089406039978733915202429082489254855389300738655452053165848308688797117318225264969285479159065535657512579652450177461951561) (192746522612494578859726596542631104800116805973005980650801466560251457873021670928675879071027228260637112421713757841074852684413258215468250760507996241920) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G034082P07LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (192746522612494578859726596542631104800116805973005980650801466560251457873021670928675879071027228260637112421713757841074852684413258215468250760507996241920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (18381740819215257535908374456656561355601959798145864548759600311303277766515891163699710757353518320144377939387679847819791096154523679301095081377792000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-38124898219001813634376507586410089406039978733915202429082489254855389300738655452053165848308688797117318225264969285479159065535657512579652450177461951561 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 192746522612494578859726596542631104800116805973005980650801466560251457873021670928675879071027228260637112421713757841074852684413258215468250760507996241920) * (18381740819215257535908374456656561355601959798145864548759600311303277766515891163699710757353518320144377939387679847819791096154523679301095081377792000000000000000000000 : Int) = (9105378197916273852427927258296692543748220959231472782178087197909522155471086033161254986638891508053819379961321579532116657763222758513972555976772111760028963602501639 : Int) * 192746522612494578859726596542631104800116805973005980650801466560251457873021670928675879071027228260637112421713757841074852684413258215468250760507996241920 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G034082P07LogY * q11EdgeS000G034082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS000G034082P07LogY) * q11EdgeS000G034082P07LogP6) / ((1 : Rat) - (q11EdgeS000G034082P07LogY ^ 2))))) + ((q11EdgeS000G034082P07LogK : Rat) * L2.lo)) = N3.frac (9105378197916273852427927258296692543748220959231472782178087197909522155471086033161254986638891508053819379961321579532116657763222758513972555976772111760028963602501639) (18381740819215257535908374456656561355601959798145864548759600311303277766515891163699710757353518320144377939387679847819791096154523679301095081377792000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (388614966745857372878813806329127030693687888371238478175891588136942392981624205474691309236791132171697428282243156656083340478570055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (500640318474011893142147004006834038441861833696119430261821991065588202267588755658898387197473320157498993303152617769025591388086384975242209767553236992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (192746522612494578859726596542631104800116805973005980650801466560251457873021670928675879071027228260637112421713757841074852684413258215468250760507996241920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-76867306619795819239202146623370253735184599071250090247052705625405036519748737201679080154177818934476993569828834236457265174525784 : Int) * 500640318474011893142147004006834038441861833696119430261821991065588202267588755658898387197473320157498993303152617769025591388086384975242209767553236992 + (83932318169409857214361052111436676413790496079149285924948202698548727064948649407584636936525389390652414695767698818429837518775461463224009 : Int) * 388614966745857372878813806329127030693687888371238478175891588136942392981624205474691309236791132171697428282243156656083340478570055) * (192746522612494578859726596542631104800116805973005980650801466560251457873021670928675879071027228260637112421713757841074852684413258215468250760507996241920 : Int) = (-38124898218937185749386061996355031395914172493076583747101544304693179184660772932213155388264848626676193675434166926163417937445466537690195344850779464631 : Int) * 388614966745857372878813806329127030693687888371238478175891588136942392981624205474691309236791132171697428282243156656083340478570055 * 500640318474011893142147004006834038441861833696119430261821991065588202267588755658898387197473320157498993303152617769025591388086384975242209767553236992 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G034082P07LogY * q11EdgeS000G034082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS000G034082P07LogY) * q11EdgeS000G034082P07LogP6) / ((1 : Rat) - (q11EdgeS000G034082P07LogY ^ 2))))) = N3.frac (-38124898218937185749386061996355031395914172493076583747101544304693179184660772932213155388264848626676193675434166926163417937445466537690195344850779464631) (192746522612494578859726596542631104800116805973005980650801466560251457873021670928675879071027228260637112421713757841074852684413258215468250760507996241920) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (192746522612494578859726596542631104800116805973005980650801466560251457873021670928675879071027228260637112421713757841074852684413258215468250760507996241920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (902188315438 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (192746522612494578859726596542631104800116805973005980650801466560251457873021670928675879071027228260637112421713757841074852684413258215468250760507996241920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-38124898218937185749386061996355031395914172493076583747101544304693179184660772932213155388264848626676193675434166926163417937445466537690195344850779464631 : Int) * 902188315438 + (1 : Int) * 192746522612494578859726596542631104800116805973005980650801466560251457873021670928675879071027228260637112421713757841074852684413258215468250760507996241920) * (192746522612494578859726596542631104800116805973005980650801466560251457873021670928675879071027228260637112421713757841074852684413258215468250760507996241920 : Int) = (-38124898218723542412053635121475673614223692056717034604805766004433049379004495281359772234155948360581161274453654425519636841079683156339041248841829540791 : Int) * 192746522612494578859726596542631104800116805973005980650801466560251457873021670928675879071027228260637112421713757841074852684413258215468250760507996241920 * 902188315438 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G034082P07LogY * q11EdgeS000G034082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS000G034082P07LogY) * q11EdgeS000G034082P07LogP6) / ((1 : Rat) - (q11EdgeS000G034082P07LogY ^ 2))))) + ((q11EdgeS000G034082P07LogUp - q11EdgeS000G034082P07LogDown) / q11EdgeS000G034082P07LogDown)) = N3.frac (-38124898218723542412053635121475673614223692056717034604805766004433049379004495281359772234155948360581161274453654425519636841079683156339041248841829540791) (192746522612494578859726596542631104800116805973005980650801466560251457873021670928675879071027228260637112421713757841074852684413258215468250760507996241920) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G034082P07LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (192746522612494578859726596542631104800116805973005980650801466560251457873021670928675879071027228260637112421713757841074852684413258215468250760507996241920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (18381740819215257535908374456656561355601959798145864548759600311303277766515891163699710757353518320144377939387679847819791096154523679301095081377792000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-38124898218723542412053635121475673614223692056717034604805766004433049379004495281359772234155948360581161274453654425519636841079683156339041248841829540791 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 192746522612494578859726596542631104800116805973005980650801466560251457873021670928675879071027228260637112421713757841074852684413258215468250760507996241920) * (18381740819215257535908374456656561355601959798145864548759600311303277766515891163699710757353518320144377939387679847819791096154523679301095081377792000000000000000000000 : Int) = (9105378197942811864218738700437930791684089534684353539421895949625692075666185066255055061409414780326390259886319108392224016397951010360446827180771218070441203703410681 : Int) * 192746522612494578859726596542631104800116805973005980650801466560251457873021670928675879071027228260637112421713757841074852684413258215468250760507996241920 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G034082P07LogY * q11EdgeS000G034082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS000G034082P07LogY) * q11EdgeS000G034082P07LogP6) / ((1 : Rat) - (q11EdgeS000G034082P07LogY ^ 2))))) + ((q11EdgeS000G034082P07LogUp - q11EdgeS000G034082P07LogDown) / q11EdgeS000G034082P07LogDown)) + ((q11EdgeS000G034082P07LogK : Rat) * L2.hi)) = N3.frac (9105378197942811864218738700437930791684089534684353539421895949625692075666185066255055061409414780326390259886319108392224016397951010360446827180771218070441203703410681) (18381740819215257535908374456656561355601959798145864548759600311303277766515891163699710757353518320144377939387679847819791096154523679301095081377792000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (18381740819215257535908374456656561355601959798145864548759600311303277766515891163699710757353518320144377939387679847819791096154523679301095081377792000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (544642060965 : Int) * 18381740819215257535908374456656561355601959798145864548759600311303277766515891163699710757353518320144377939387679847819791096154523679301095081377792000000000000000000000 ≤ (9105378197916273852427927258296692543748220959231472782178087197909522155471086033161254986638891508053819379961321579532116657763222758513972555976772111760028963602501639 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5158416513232152015125580028582886533477719174309689813692581617272917602627524194923486151199683009181923385384446322609499598943791959186955586381158063492834122597924864 rfl
  have hInt115 : (9105378197916273852427927258296692543748220959231472782178087197909522155471086033161254986638891508053819379961321579532116657763222758513972555976772111760028963602501639 : Int) * 1099511627776 < ((544642060965 : Int)+1) * 18381740819215257535908374456656561355601959798145864548759600311303277766515891163699710757353518320144377939387679847819791096154523679301095081377792000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13223324305983105520782794428073674822124240623836174735067018694030360163888366968776224606153835310962454554003233525210291497210731720114139494996633936507165877402075135 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G034082P07LogY * q11EdgeS000G034082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS000G034082P07LogY) * q11EdgeS000G034082P07LogP6) / ((1 : Rat) - (q11EdgeS000G034082P07LogY ^ 2))))) + ((q11EdgeS000G034082P07LogK : Rat) * L2.lo))) = N3.frac (544642060965) 1099511627776 := root129_rdn_cert (544642060965 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (18381740819215257535908374456656561355601959798145864548759600311303277766515891163699710757353518320144377939387679847819791096154523679301095081377792000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((544642060967 : Int)-1) * 18381740819215257535908374456656561355601959798145864548759600311303277766515891163699710757353518320144377939387679847819791096154523679301095081377792000000000000000000000 < (9105378197942811864218738700437930791684089534684353539421895949625692075666185066255055061409414780326390259886319108392224016397951010360446827180771218070441203703410681 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15955528236070664027816114456123454630478957161731489162413603799890993210599446535672328153550619631708219195750946157375577693921071857898201245214001714437877389334675455 rfl
  have hInt119 : (9105378197942811864218738700437930791684089534684353539421895949625692075666185066255055061409414780326390259886319108392224016397951010360446827180771218070441203703410681 : Int) * 1099511627776 ≤ (544642060967 : Int) * 18381740819215257535908374456656561355601959798145864548759600311303277766515891163699710757353518320144377939387679847819791096154523679301095081377792000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2426212583144593508092260000533106725123002636414375386345996511412284555916444628027382603802898688436158743636733690444213402233451821402893836163790285562122610665324544 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G034082P07LogY * q11EdgeS000G034082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS000G034082P07LogY) * q11EdgeS000G034082P07LogP6) / ((1 : Rat) - (q11EdgeS000G034082P07LogY ^ 2))))) + ((q11EdgeS000G034082P07LogUp - q11EdgeS000G034082P07LogDown) / q11EdgeS000G034082P07LogDown)) + ((q11EdgeS000G034082P07LogK : Rat) * L2.hi))) = N3.frac (544642060967) 1099511627776 := root129_rup_cert (544642060967 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G034082P07LogPositive.lo = N3.frac (544642060965) (1099511627776) := rfl
  have hBridge122 : q11EdgeS000G034082P07LogPositive.hi = N3.frac (544642060967) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (544642060965 : Int) * 1099511627776 = (544642060965 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G034082P07LogY * q11EdgeS000G034082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS000G034082P07LogY) * q11EdgeS000G034082P07LogP6) / ((1 : Rat) - (q11EdgeS000G034082P07LogY ^ 2))))) + ((q11EdgeS000G034082P07LogK : Rat) * L2.lo))) = q11EdgeS000G034082P07LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (544642060967 : Int) * 1099511627776 = (544642060967 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G034082P07LogY * q11EdgeS000G034082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS000G034082P07LogY) * q11EdgeS000G034082P07LogP6) / ((1 : Rat) - (q11EdgeS000G034082P07LogY ^ 2))))) + ((q11EdgeS000G034082P07LogUp - q11EdgeS000G034082P07LogDown) / q11EdgeS000G034082P07LogDown)) + ((q11EdgeS000G034082P07LogK : Rat) * L2.hi))) = q11EdgeS000G034082P07LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G034082P07LogValue : QI := ⟨((544642060965 : Rat) / 1099511627776), ((544642060967 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G034082P07LogValue_exact : logI q11EdgeS000G034082P07LogArgument = q11EdgeS000G034082P07LogValue := by
  refine q11LogI082_exact q11EdgeS000G034082P07LogArgument q11EdgeS000G034082P07LogK q11EdgeS000G034082P07LogPositive q11EdgeS000G034082P07LogValue q11EdgeS000G034082P07LogK_exact q11EdgeS000G034082P07LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G034082P07LogArgument = N3.frac (40121362268732840855094852918858115950569) (24448279578549908442893309644110562890625) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (24448279578549908442893309644110562890625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24448279578549908442893309644110562890624 rfl
  have hInt7 : (0 : Int) * 24448279578549908442893309644110562890625 < (40121362268732840855094852918858115950569 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40121362268732840855094852918858115950568 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G034082P07LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G034082P07LogPositive.lo = N3.frac (544642060965) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G034082P07LogPositive.hi = N3.frac (544642060967) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G034082P07LogValue.lo = N3.frac (544642060965) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G034082P07LogValue.hi = N3.frac (544642060967) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (544642060965 : Int) * 1099511627776 = (544642060965 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G034082P07LogPositive.lo = q11EdgeS000G034082P07LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (544642060967 : Int) * 1099511627776 = (544642060967 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G034082P07LogPositive.hi = q11EdgeS000G034082P07LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G034082P07AtanMagnitude : Rat := ((200079171309446469587 : Rat) / 9470347240625000000)
def q11EdgeS000G034082P07AtanReduced : Rat := ((9470347240625000000 : Rat) / 200079171309446469587)
def q11EdgeS000G034082P07AtanRatio : Rat := ((9470347240625000000 : Rat) / 200079171309446469587)
def q11EdgeS000G034082P07AtanDown : Rat := ((13010795729 : Rat) / 274877906944)
def q11EdgeS000G034082P07AtanUp : Rat := ((52043182917 : Rat) / 1099511627776)
def q11EdgeS000G034082P07AtanIndex : Nat := 0
theorem q11EdgeS000G034082P07AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G034082P07AtanArgument = q11EdgeS000G034082P07AtanMagnitude := by
  have hBridge1 : q11EdgeS000G034082P07AtanArgument = N3.frac (200079171309446469587) (9470347240625000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (9470347240625000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9470347240624999999 rfl
  have hInt5 : (0 : Int) * 9470347240625000000 ≤ (200079171309446469587 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 200079171309446469587 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G034082P07AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G034082P07AtanMagnitude = N3.frac (200079171309446469587) (9470347240625000000) := rfl
  have hInt8 : (9470347240625000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (9470347240625000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (200079171309446469587 : Int) * 9470347240625000000 = (200079171309446469587 : Int) * 9470347240625000000 := rfl
  have hBridge11 : q11EdgeS000G034082P07AtanArgument = q11EdgeS000G034082P07AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G034082P07AtanReduced_exact : q11AtanPArg082 q11EdgeS000G034082P07AtanMagnitude = q11EdgeS000G034082P07AtanReduced := by
  have hBridge1 : q11EdgeS000G034082P07AtanMagnitude = N3.frac (200079171309446469587) (9470347240625000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (9470347240625000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9470347240624999999 rfl
  have hInt5 : (1 : Int) * 9470347240625000000 < (200079171309446469587 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 190608824068821469586 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G034082P07AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (9470347240625000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (200079171309446469587 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (200079171309446469587 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 9470347240625000000 * (200079171309446469587 : Int) = (9470347240625000000 : Int) * 1 * (200079171309446469587 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G034082P07AtanMagnitude) = N3.frac (9470347240625000000) (200079171309446469587) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G034082P07AtanReduced = N3.frac (9470347240625000000) (200079171309446469587) := rfl
  have hInt14 : (200079171309446469587 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (200079171309446469587 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9470347240625000000 : Int) * 200079171309446469587 = (9470347240625000000 : Int) * 200079171309446469587 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G034082P07AtanMagnitude) = q11EdgeS000G034082P07AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G034082P07AtanIndex_exact : atIdx q11EdgeS000G034082P07AtanReduced = q11EdgeS000G034082P07AtanIndex := by
  have hBridge1 : q11EdgeS000G034082P07AtanReduced = N3.frac (9470347240625000000) (200079171309446469587) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (200079171309446469587 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 200079171309446469586 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (9470347240625000000 : Int) * 8 < (1 : Int) * 200079171309446469587 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 124316393384446469586 rfl
  have hBridge13 : q11EdgeS000G034082P07AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G034082P07AtanIndex]
theorem q11EdgeS000G034082P07AtanRatio_exact : (q11EdgeS000G034082P07AtanReduced - (q11EdgeS000G034082P07AtanIndex : Rat) / 4) / (1 + q11EdgeS000G034082P07AtanReduced * ((q11EdgeS000G034082P07AtanIndex : Rat) / 4)) = q11EdgeS000G034082P07AtanRatio := by
  have hBridge1 : q11EdgeS000G034082P07AtanReduced = N3.frac (9470347240625000000) (200079171309446469587) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G034082P07AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G034082P07AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G034082P07AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G034082P07AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (200079171309446469587 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (200079171309446469587 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((9470347240625000000 : Int) * 1 - (0 : Int) * 200079171309446469587) * (200079171309446469587 : Int) = (9470347240625000000 : Int) * 200079171309446469587 * 1 := rfl
  have hBridge16 : (q11EdgeS000G034082P07AtanReduced - ((q11EdgeS000G034082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (9470347240625000000) (200079171309446469587) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (200079171309446469587 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9470347240625000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 200079171309446469587 * 1 := rfl
  have hBridge22 : (q11EdgeS000G034082P07AtanReduced * ((q11EdgeS000G034082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G034082P07AtanReduced * ((q11EdgeS000G034082P07AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (200079171309446469587 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (200079171309446469587 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (9470347240625000000 : Int) * 1 * (200079171309446469587 : Int) = (9470347240625000000 : Int) * 200079171309446469587 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G034082P07AtanReduced - ((q11EdgeS000G034082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G034082P07AtanReduced * ((q11EdgeS000G034082P07AtanIndex : Rat) / (4 : Rat))))) = N3.frac (9470347240625000000) (200079171309446469587) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G034082P07AtanRatio = N3.frac (9470347240625000000) (200079171309446469587) := rfl
  have hInt35 : (200079171309446469587 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (200079171309446469587 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (9470347240625000000 : Int) * 200079171309446469587 = (9470347240625000000 : Int) * 200079171309446469587 := rfl
  have hBridge38 : ((q11EdgeS000G034082P07AtanReduced - ((q11EdgeS000G034082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G034082P07AtanReduced * ((q11EdgeS000G034082P07AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G034082P07AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G034082P07AtanDown_exact : rdn q11EdgeS000G034082P07AtanRatio = q11EdgeS000G034082P07AtanDown := by
  have hBridge1 : q11EdgeS000G034082P07AtanRatio = N3.frac (9470347240625000000) (200079171309446469587) := rfl
  have hInt2 : 0 < (200079171309446469587 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (52043182916 : Int) * 200079171309446469587 ≤ (9470347240625000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4321850173328024308 rfl
  have hInt4 : (9470347240625000000 : Int) * 1099511627776 < ((52043182916 : Int)+1) * 200079171309446469587 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 195757321136118445278 rfl
  have hBridge5 : (rdn q11EdgeS000G034082P07AtanRatio) = N3.frac (52043182916) 1099511627776 := root129_rdn_cert (52043182916 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G034082P07AtanDown = N3.frac (13010795729) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (52043182916 : Int) * 274877906944 = (13010795729 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G034082P07AtanRatio) = q11EdgeS000G034082P07AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G034082P07AtanUp_exact : rup q11EdgeS000G034082P07AtanRatio = q11EdgeS000G034082P07AtanUp := by
  have hBridge1 : q11EdgeS000G034082P07AtanRatio = N3.frac (9470347240625000000) (200079171309446469587) := rfl
  have hInt2 : 0 < (200079171309446469587 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((52043182917 : Int)-1) * 200079171309446469587 < (9470347240625000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4321850173328024307 rfl
  have hInt4 : (9470347240625000000 : Int) * 1099511627776 ≤ (52043182917 : Int) * 200079171309446469587 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 195757321136118445279 rfl
  have hBridge5 : (rup q11EdgeS000G034082P07AtanRatio) = N3.frac (52043182917) 1099511627776 := root129_rup_cert (52043182917 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G034082P07AtanUp = N3.frac (52043182917) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (52043182917 : Int) * 1099511627776 = (52043182917 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G034082P07AtanRatio) = q11EdgeS000G034082P07AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G034082P07AtanH0 : Rat := ((8526633040851621606327836708535724702419221965271710769244205610475206651140183688589764184258634041012372285703749733 : Rat) / (3465 * 2 ^ 380))
def q11EdgeS000G034082P07AtanH1 : Rat := ((37593902251318495312224476258821598640480436830598988048681173191807050304177714241766931543227 : Rat) / (3465 * 2 ^ 304))
def q11EdgeS000G034082P07AtanH2 : Rat := ((298454341548374172386942203042279945034517459697359198765640945048029733 : Rat) / (3465 * 2 ^ 228))
def q11EdgeS000G034082P07AtanH3 : Rat := ((564207023444419445240994953828273726087877568255 : Rat) / (693 * 2 ^ 152))
def q11EdgeS000G034082P07AtanH4 : Rat := ((829612973735541675837527 : Rat) / (99 * 2 ^ 76))
def q11EdgeS000G034082P07AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G034082P07AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G034082P07AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G034082P07AtanP1 : Rat := ((169280805501764641441 : Rat) / (1 * 2 ^ 76))
def q11EdgeS000G034082P07AtanP2 : Rat := ((28655991111326270099105435410415294556481 : Rat) / (1 * 2 ^ 152))
def q11EdgeS000G034082P07AtanP3 : Rat := ((4850909257776718725135106916392164780394436597240088087729121 : Rat) / (1 * 2 ^ 228))
def q11EdgeS000G034082P07AtanP4 : Rat := ((821165826572410200440607344522860905902532171078665875527077154353062750499103361 : Rat) / (1 * 2 ^ 304))
def q11EdgeS000G034082P07AtanP5 : Rat := ((139007612572699966054505160216994519494994355136294773050507473224481921860709512052641446724162983201 : Rat) / (1 * 2 ^ 380))
def q11EdgeS000G034082P07AtanP6 : Rat := ((23531320627183876157289549410798460119665350736995790898564174210926597526101083696853834338782626179951900101694671432641 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS000G034082P07AtanH6_exact : hsum (-q11EdgeS000G034082P07AtanDown ^ 2) 6 0 = q11EdgeS000G034082P07AtanH6 := by
  have hBridge1 : q11EdgeS000G034082P07AtanDown = N3.frac (13010795729) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (13010795729 : Int) * (13010795729 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (169280805501764641441 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G034082P07AtanDown * q11EdgeS000G034082P07AtanDown) = N3.frac (169280805501764641441) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G034082P07AtanDown ^ 2) = (q11EdgeS000G034082P07AtanDown * q11EdgeS000G034082P07AtanDown) := pow_two q11EdgeS000G034082P07AtanDown
  have hBridge8 : (q11EdgeS000G034082P07AtanDown ^ 2) = N3.frac (169280805501764641441) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G034082P07AtanDown ^ 2)) = N3.frac (-169280805501764641441) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (169280805501764641441) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G034082P07AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G034082P07AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G034082P07AtanH5_exact : hsum (-q11EdgeS000G034082P07AtanDown ^ 2) 5 1 = q11EdgeS000G034082P07AtanH5 := by
  have hBridge1 : q11EdgeS000G034082P07AtanDown = N3.frac (13010795729) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (13010795729 : Int) * (13010795729 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (169280805501764641441 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G034082P07AtanDown * q11EdgeS000G034082P07AtanDown) = N3.frac (169280805501764641441) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G034082P07AtanDown ^ 2) = (q11EdgeS000G034082P07AtanDown * q11EdgeS000G034082P07AtanDown) := pow_two q11EdgeS000G034082P07AtanDown
  have hBridge8 : (q11EdgeS000G034082P07AtanDown ^ 2) = N3.frac (169280805501764641441) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G034082P07AtanDown ^ 2)) = N3.frac (-169280805501764641441) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (169280805501764641441) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G034082P07AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G034082P07AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-169280805501764641441 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G034082P07AtanDown ^ 2)) * q11EdgeS000G034082P07AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G034082P07AtanDown ^ 2)) * q11EdgeS000G034082P07AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G034082P07AtanDown ^ 2)) * q11EdgeS000G034082P07AtanH6)) = q11EdgeS000G034082P07AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G034082P07AtanDown ^ 2) 5 0 q11EdgeS000G034082P07AtanH6 q11EdgeS000G034082P07AtanH5 q11EdgeS000G034082P07AtanH6_exact hBridge33
private theorem root158SharedFracBridge_6e64d83808ff5f45 : q11EdgeS000G034082P07AtanH4 = N3.frac (829612973735541675837527) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS000G034082P07AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G034082P07AtanH4_exact : hsum (-q11EdgeS000G034082P07AtanDown ^ 2) 4 2 = q11EdgeS000G034082P07AtanH4 := by
  have hBridge1 : q11EdgeS000G034082P07AtanDown = N3.frac (13010795729) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (13010795729 : Int) * (13010795729 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (169280805501764641441 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G034082P07AtanDown * q11EdgeS000G034082P07AtanDown) = N3.frac (169280805501764641441) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G034082P07AtanDown ^ 2) = (q11EdgeS000G034082P07AtanDown * q11EdgeS000G034082P07AtanDown) := pow_two q11EdgeS000G034082P07AtanDown
  have hBridge8 : (q11EdgeS000G034082P07AtanDown ^ 2) = N3.frac (169280805501764641441) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G034082P07AtanDown ^ 2)) = N3.frac (-169280805501764641441) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (169280805501764641441) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G034082P07AtanH4 = N3.frac (829612973735541675837527) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_6e64d83808ff5f45
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G034082P07AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-169280805501764641441 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-169280805501764641441 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G034082P07AtanDown ^ 2)) * q11EdgeS000G034082P07AtanH5) = N3.frac (-169280805501764641441) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-169280805501764641441 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (829612973735541675837527 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G034082P07AtanDown ^ 2)) * q11EdgeS000G034082P07AtanH5)) = N3.frac (829612973735541675837527) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (829612973735541675837527 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (829612973735541675837527 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G034082P07AtanDown ^ 2)) * q11EdgeS000G034082P07AtanH5)) = q11EdgeS000G034082P07AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G034082P07AtanDown ^ 2) 4 1 q11EdgeS000G034082P07AtanH5 q11EdgeS000G034082P07AtanH4 q11EdgeS000G034082P07AtanH5_exact hBridge33
private theorem root158SharedFracBridge_ba0a7d0b24134da5 : q11EdgeS000G034082P07AtanH3 = N3.frac (564207023444419445240994953828273726087877568255) (((693 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS000G034082P07AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G034082P07AtanH3_exact : hsum (-q11EdgeS000G034082P07AtanDown ^ 2) 3 3 = q11EdgeS000G034082P07AtanH3 := by
  have hBridge1 : q11EdgeS000G034082P07AtanDown = N3.frac (13010795729) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (13010795729 : Int) * (13010795729 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (169280805501764641441 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G034082P07AtanDown * q11EdgeS000G034082P07AtanDown) = N3.frac (169280805501764641441) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G034082P07AtanDown ^ 2) = (q11EdgeS000G034082P07AtanDown * q11EdgeS000G034082P07AtanDown) := pow_two q11EdgeS000G034082P07AtanDown
  have hBridge8 : (q11EdgeS000G034082P07AtanDown ^ 2) = N3.frac (169280805501764641441) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G034082P07AtanDown ^ 2)) = N3.frac (-169280805501764641441) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (169280805501764641441) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G034082P07AtanH3 = N3.frac (564207023444419445240994953828273726087877568255) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_ba0a7d0b24134da5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G034082P07AtanH4 = N3.frac (829612973735541675837527) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_6e64d83808ff5f45
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-169280805501764641441 : Int) * (829612973735541675837527 : Int) * (((99 * 2 ^ 152 : Nat) : Int) : Int) = (-140437552448666808298041439103763988527156407 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G034082P07AtanDown ^ 2)) * q11EdgeS000G034082P07AtanH4) = N3.frac (-140437552448666808298041439103763988527156407) (((99 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 152 : Nat) : Int) + (-140437552448666808298041439103763988527156407 : Int) * 7) * (((693 * 2 ^ 152 : Nat) : Int) : Int) = (564207023444419445240994953828273726087877568255 : Int) * 7 * ((99 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G034082P07AtanDown ^ 2)) * q11EdgeS000G034082P07AtanH4)) = N3.frac (564207023444419445240994953828273726087877568255) (((693 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (564207023444419445240994953828273726087877568255 : Int) * ((693 * 2 ^ 152 : Nat) : Int) = (564207023444419445240994953828273726087877568255 : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G034082P07AtanDown ^ 2)) * q11EdgeS000G034082P07AtanH4)) = q11EdgeS000G034082P07AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G034082P07AtanDown ^ 2) 3 2 q11EdgeS000G034082P07AtanH4 q11EdgeS000G034082P07AtanH3 q11EdgeS000G034082P07AtanH4_exact hBridge33
private theorem root158SharedFracBridge_20fc7810dfaac788 : q11EdgeS000G034082P07AtanH2 = N3.frac (298454341548374172386942203042279945034517459697359198765640945048029733) (((3465 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS000G034082P07AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G034082P07AtanH2_exact : hsum (-q11EdgeS000G034082P07AtanDown ^ 2) 2 4 = q11EdgeS000G034082P07AtanH2 := by
  have hBridge1 : q11EdgeS000G034082P07AtanDown = N3.frac (13010795729) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (13010795729 : Int) * (13010795729 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (169280805501764641441 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G034082P07AtanDown * q11EdgeS000G034082P07AtanDown) = N3.frac (169280805501764641441) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G034082P07AtanDown ^ 2) = (q11EdgeS000G034082P07AtanDown * q11EdgeS000G034082P07AtanDown) := pow_two q11EdgeS000G034082P07AtanDown
  have hBridge8 : (q11EdgeS000G034082P07AtanDown ^ 2) = N3.frac (169280805501764641441) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G034082P07AtanDown ^ 2)) = N3.frac (-169280805501764641441) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (169280805501764641441) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G034082P07AtanH2 = N3.frac (298454341548374172386942203042279945034517459697359198765640945048029733) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_20fc7810dfaac788
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G034082P07AtanH3 = N3.frac (564207023444419445240994953828273726087877568255) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_ba0a7d0b24134da5
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-169280805501764641441 : Int) * (564207023444419445240994953828273726087877568255 : Int) * (((693 * 2 ^ 228 : Nat) : Int) : Int) = (-95509419398424331265132048518743974954239531954133780967177079055455 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G034082P07AtanDown ^ 2)) * q11EdgeS000G034082P07AtanH3) = N3.frac (-95509419398424331265132048518743974954239531954133780967177079055455) (((693 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 228 : Nat) : Int) + (-95509419398424331265132048518743974954239531954133780967177079055455 : Int) * 5) * (((3465 * 2 ^ 228 : Nat) : Int) : Int) = (298454341548374172386942203042279945034517459697359198765640945048029733 : Int) * 5 * ((693 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G034082P07AtanDown ^ 2)) * q11EdgeS000G034082P07AtanH3)) = N3.frac (298454341548374172386942203042279945034517459697359198765640945048029733) (((3465 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (298454341548374172386942203042279945034517459697359198765640945048029733 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) = (298454341548374172386942203042279945034517459697359198765640945048029733 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G034082P07AtanDown ^ 2)) * q11EdgeS000G034082P07AtanH3)) = q11EdgeS000G034082P07AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G034082P07AtanDown ^ 2) 2 3 q11EdgeS000G034082P07AtanH3 q11EdgeS000G034082P07AtanH2 q11EdgeS000G034082P07AtanH3_exact hBridge33
private theorem root158SharedFracBridge_f5757a79dbc2d954 : q11EdgeS000G034082P07AtanH1 = N3.frac (37593902251318495312224476258821598640480436830598988048681173191807050304177714241766931543227) (((3465 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS000G034082P07AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G034082P07AtanH1_exact : hsum (-q11EdgeS000G034082P07AtanDown ^ 2) 1 5 = q11EdgeS000G034082P07AtanH1 := by
  have hBridge1 : q11EdgeS000G034082P07AtanDown = N3.frac (13010795729) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (13010795729 : Int) * (13010795729 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (169280805501764641441 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G034082P07AtanDown * q11EdgeS000G034082P07AtanDown) = N3.frac (169280805501764641441) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G034082P07AtanDown ^ 2) = (q11EdgeS000G034082P07AtanDown * q11EdgeS000G034082P07AtanDown) := pow_two q11EdgeS000G034082P07AtanDown
  have hBridge8 : (q11EdgeS000G034082P07AtanDown ^ 2) = N3.frac (169280805501764641441) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G034082P07AtanDown ^ 2)) = N3.frac (-169280805501764641441) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (169280805501764641441) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G034082P07AtanH1 = N3.frac (37593902251318495312224476258821598640480436830598988048681173191807050304177714241766931543227) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_f5757a79dbc2d954
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G034082P07AtanH2 = N3.frac (298454341548374172386942203042279945034517459697359198765640945048029733) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_20fc7810dfaac788
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-169280805501764641441 : Int) * (298454341548374172386942203042279945034517459697359198765640945048029733 : Int) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (-50522591342807562016400062983709775750699084347513863074702312261916115448748088502251965253 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G034082P07AtanDown ^ 2)) * q11EdgeS000G034082P07AtanH2) = N3.frac (-50522591342807562016400062983709775750699084347513863074702312261916115448748088502251965253) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) + (-50522591342807562016400062983709775750699084347513863074702312261916115448748088502251965253 : Int) * 3) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (37593902251318495312224476258821598640480436830598988048681173191807050304177714241766931543227 : Int) * 3 * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G034082P07AtanDown ^ 2)) * q11EdgeS000G034082P07AtanH2)) = N3.frac (37593902251318495312224476258821598640480436830598988048681173191807050304177714241766931543227) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (37593902251318495312224476258821598640480436830598988048681173191807050304177714241766931543227 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) = (37593902251318495312224476258821598640480436830598988048681173191807050304177714241766931543227 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G034082P07AtanDown ^ 2)) * q11EdgeS000G034082P07AtanH2)) = q11EdgeS000G034082P07AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G034082P07AtanDown ^ 2) 1 4 q11EdgeS000G034082P07AtanH2 q11EdgeS000G034082P07AtanH1 q11EdgeS000G034082P07AtanH2_exact hBridge33
private theorem root158SharedFracBridge_a6d877a42507e34c : q11EdgeS000G034082P07AtanH0 = N3.frac (8526633040851621606327836708535724702419221965271710769244205610475206651140183688589764184258634041012372285703749733) (((3465 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS000G034082P07AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G034082P07AtanH0_exact : hsum (-q11EdgeS000G034082P07AtanDown ^ 2) 0 6 = q11EdgeS000G034082P07AtanH0 := by
  have hBridge1 : q11EdgeS000G034082P07AtanDown = N3.frac (13010795729) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (13010795729 : Int) * (13010795729 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (169280805501764641441 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G034082P07AtanDown * q11EdgeS000G034082P07AtanDown) = N3.frac (169280805501764641441) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G034082P07AtanDown ^ 2) = (q11EdgeS000G034082P07AtanDown * q11EdgeS000G034082P07AtanDown) := pow_two q11EdgeS000G034082P07AtanDown
  have hBridge8 : (q11EdgeS000G034082P07AtanDown ^ 2) = N3.frac (169280805501764641441) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G034082P07AtanDown ^ 2)) = N3.frac (-169280805501764641441) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (169280805501764641441) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G034082P07AtanH0 = N3.frac (8526633040851621606327836708535724702419221965271710769244205610475206651140183688589764184258634041012372285703749733) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_a6d877a42507e34c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G034082P07AtanH1 = N3.frac (37593902251318495312224476258821598640480436830598988048681173191807050304177714241766931543227) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_f5757a79dbc2d954
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-169280805501764641441 : Int) * (37593902251318495312224476258821598640480436830598988048681173191807050304177714241766931543227 : Int) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (-6363926055057798081342913151626662243359070488462524783346679881757469999680984444637851564880502449813088447070107 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G034082P07AtanDown ^ 2)) * q11EdgeS000G034082P07AtanH1) = N3.frac (-6363926055057798081342913151626662243359070488462524783346679881757469999680984444637851564880502449813088447070107) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) + (-6363926055057798081342913151626662243359070488462524783346679881757469999680984444637851564880502449813088447070107 : Int) * 1) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (8526633040851621606327836708535724702419221965271710769244205610475206651140183688589764184258634041012372285703749733 : Int) * 1 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G034082P07AtanDown ^ 2)) * q11EdgeS000G034082P07AtanH1)) = N3.frac (8526633040851621606327836708535724702419221965271710769244205610475206651140183688589764184258634041012372285703749733) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8526633040851621606327836708535724702419221965271710769244205610475206651140183688589764184258634041012372285703749733 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) = (8526633040851621606327836708535724702419221965271710769244205610475206651140183688589764184258634041012372285703749733 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G034082P07AtanDown ^ 2)) * q11EdgeS000G034082P07AtanH1)) = q11EdgeS000G034082P07AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G034082P07AtanDown ^ 2) 0 5 q11EdgeS000G034082P07AtanH1 q11EdgeS000G034082P07AtanH0 q11EdgeS000G034082P07AtanH1_exact hBridge33
theorem q11EdgeS000G034082P07AtanP0_exact : (q11EdgeS000G034082P07AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G034082P07AtanP0 := by
  have hBridge1 : q11EdgeS000G034082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G034082P07AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_8e62100378787d5a : q11EdgeS000G034082P07AtanP1 = N3.frac (169280805501764641441) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS000G034082P07AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G034082P07AtanP1_exact : (q11EdgeS000G034082P07AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G034082P07AtanP1 := by
  have hBridge1 : q11EdgeS000G034082P07AtanP1 = N3.frac (169280805501764641441) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_8e62100378787d5a
  have hBridge2 : q11EdgeS000G034082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G034082P07AtanDown = N3.frac (13010795729) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (13010795729 : Int) * (13010795729 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (169280805501764641441 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G034082P07AtanDown * q11EdgeS000G034082P07AtanDown) = N3.frac (169280805501764641441) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G034082P07AtanDown ^ 2) = (q11EdgeS000G034082P07AtanDown * q11EdgeS000G034082P07AtanDown) := pow_two q11EdgeS000G034082P07AtanDown
  have hBridge10 : (q11EdgeS000G034082P07AtanDown ^ 2) = N3.frac (169280805501764641441) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (169280805501764641441 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (169280805501764641441 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G034082P07AtanP0 * (q11EdgeS000G034082P07AtanDown ^ 2)) = N3.frac (169280805501764641441) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (169280805501764641441 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (169280805501764641441 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G034082P07AtanP0 * (q11EdgeS000G034082P07AtanDown ^ 2)) = q11EdgeS000G034082P07AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G034082P07AtanDown ^ 2) 0 q11EdgeS000G034082P07AtanP0 q11EdgeS000G034082P07AtanP1 q11EdgeS000G034082P07AtanP0_exact hBridge19
private theorem root158SharedFracBridge_bb085ee236d6e9ab : q11EdgeS000G034082P07AtanP2 = N3.frac (28655991111326270099105435410415294556481) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS000G034082P07AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G034082P07AtanP2_exact : (q11EdgeS000G034082P07AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G034082P07AtanP2 := by
  have hBridge1 : q11EdgeS000G034082P07AtanP2 = N3.frac (28655991111326270099105435410415294556481) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_bb085ee236d6e9ab
  have hBridge2 : q11EdgeS000G034082P07AtanP1 = N3.frac (169280805501764641441) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_8e62100378787d5a
  have hBridge3 : q11EdgeS000G034082P07AtanDown = N3.frac (13010795729) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (13010795729 : Int) * (13010795729 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (169280805501764641441 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G034082P07AtanDown * q11EdgeS000G034082P07AtanDown) = N3.frac (169280805501764641441) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G034082P07AtanDown ^ 2) = (q11EdgeS000G034082P07AtanDown * q11EdgeS000G034082P07AtanDown) := pow_two q11EdgeS000G034082P07AtanDown
  have hBridge10 : (q11EdgeS000G034082P07AtanDown ^ 2) = N3.frac (169280805501764641441) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (169280805501764641441 : Int) * (169280805501764641441 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (28655991111326270099105435410415294556481 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G034082P07AtanP1 * (q11EdgeS000G034082P07AtanDown ^ 2)) = N3.frac (28655991111326270099105435410415294556481) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (28655991111326270099105435410415294556481 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (28655991111326270099105435410415294556481 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G034082P07AtanP1 * (q11EdgeS000G034082P07AtanDown ^ 2)) = q11EdgeS000G034082P07AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G034082P07AtanDown ^ 2) 1 q11EdgeS000G034082P07AtanP1 q11EdgeS000G034082P07AtanP2 q11EdgeS000G034082P07AtanP1_exact hBridge19
private theorem root158SharedFracBridge_1294d2620f8822fb : q11EdgeS000G034082P07AtanP3 = N3.frac (4850909257776718725135106916392164780394436597240088087729121) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS000G034082P07AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G034082P07AtanP3_exact : (q11EdgeS000G034082P07AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G034082P07AtanP3 := by
  have hBridge1 : q11EdgeS000G034082P07AtanP3 = N3.frac (4850909257776718725135106916392164780394436597240088087729121) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_1294d2620f8822fb
  have hBridge2 : q11EdgeS000G034082P07AtanP2 = N3.frac (28655991111326270099105435410415294556481) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_bb085ee236d6e9ab
  have hBridge3 : q11EdgeS000G034082P07AtanDown = N3.frac (13010795729) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (13010795729 : Int) * (13010795729 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (169280805501764641441 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G034082P07AtanDown * q11EdgeS000G034082P07AtanDown) = N3.frac (169280805501764641441) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G034082P07AtanDown ^ 2) = (q11EdgeS000G034082P07AtanDown * q11EdgeS000G034082P07AtanDown) := pow_two q11EdgeS000G034082P07AtanDown
  have hBridge10 : (q11EdgeS000G034082P07AtanDown ^ 2) = N3.frac (169280805501764641441) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (28655991111326270099105435410415294556481 : Int) * (169280805501764641441 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (4850909257776718725135106916392164780394436597240088087729121 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G034082P07AtanP2 * (q11EdgeS000G034082P07AtanDown ^ 2)) = N3.frac (4850909257776718725135106916392164780394436597240088087729121) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4850909257776718725135106916392164780394436597240088087729121 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (4850909257776718725135106916392164780394436597240088087729121 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G034082P07AtanP2 * (q11EdgeS000G034082P07AtanDown ^ 2)) = q11EdgeS000G034082P07AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G034082P07AtanDown ^ 2) 2 q11EdgeS000G034082P07AtanP2 q11EdgeS000G034082P07AtanP3 q11EdgeS000G034082P07AtanP2_exact hBridge19
private theorem root158SharedFracBridge_57f388098ae1eb68 : q11EdgeS000G034082P07AtanP4 = N3.frac (821165826572410200440607344522860905902532171078665875527077154353062750499103361) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS000G034082P07AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G034082P07AtanP4_exact : (q11EdgeS000G034082P07AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G034082P07AtanP4 := by
  have hBridge1 : q11EdgeS000G034082P07AtanP4 = N3.frac (821165826572410200440607344522860905902532171078665875527077154353062750499103361) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_57f388098ae1eb68
  have hBridge2 : q11EdgeS000G034082P07AtanP3 = N3.frac (4850909257776718725135106916392164780394436597240088087729121) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_1294d2620f8822fb
  have hBridge3 : q11EdgeS000G034082P07AtanDown = N3.frac (13010795729) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (13010795729 : Int) * (13010795729 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (169280805501764641441 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G034082P07AtanDown * q11EdgeS000G034082P07AtanDown) = N3.frac (169280805501764641441) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G034082P07AtanDown ^ 2) = (q11EdgeS000G034082P07AtanDown * q11EdgeS000G034082P07AtanDown) := pow_two q11EdgeS000G034082P07AtanDown
  have hBridge10 : (q11EdgeS000G034082P07AtanDown ^ 2) = N3.frac (169280805501764641441) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4850909257776718725135106916392164780394436597240088087729121 : Int) * (169280805501764641441 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (821165826572410200440607344522860905902532171078665875527077154353062750499103361 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G034082P07AtanP3 * (q11EdgeS000G034082P07AtanDown ^ 2)) = N3.frac (821165826572410200440607344522860905902532171078665875527077154353062750499103361) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (821165826572410200440607344522860905902532171078665875527077154353062750499103361 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (821165826572410200440607344522860905902532171078665875527077154353062750499103361 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G034082P07AtanP3 * (q11EdgeS000G034082P07AtanDown ^ 2)) = q11EdgeS000G034082P07AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G034082P07AtanDown ^ 2) 3 q11EdgeS000G034082P07AtanP3 q11EdgeS000G034082P07AtanP4 q11EdgeS000G034082P07AtanP3_exact hBridge19
private theorem root158SharedFracBridge_4969c465e9b7d374 : q11EdgeS000G034082P07AtanP5 = N3.frac (139007612572699966054505160216994519494994355136294773050507473224481921860709512052641446724162983201) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS000G034082P07AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G034082P07AtanP5_exact : (q11EdgeS000G034082P07AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G034082P07AtanP5 := by
  have hBridge1 : q11EdgeS000G034082P07AtanP5 = N3.frac (139007612572699966054505160216994519494994355136294773050507473224481921860709512052641446724162983201) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_4969c465e9b7d374
  have hBridge2 : q11EdgeS000G034082P07AtanP4 = N3.frac (821165826572410200440607344522860905902532171078665875527077154353062750499103361) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_57f388098ae1eb68
  have hBridge3 : q11EdgeS000G034082P07AtanDown = N3.frac (13010795729) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (13010795729 : Int) * (13010795729 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (169280805501764641441 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G034082P07AtanDown * q11EdgeS000G034082P07AtanDown) = N3.frac (169280805501764641441) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G034082P07AtanDown ^ 2) = (q11EdgeS000G034082P07AtanDown * q11EdgeS000G034082P07AtanDown) := pow_two q11EdgeS000G034082P07AtanDown
  have hBridge10 : (q11EdgeS000G034082P07AtanDown ^ 2) = N3.frac (169280805501764641441) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (821165826572410200440607344522860905902532171078665875527077154353062750499103361 : Int) * (169280805501764641441 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (139007612572699966054505160216994519494994355136294773050507473224481921860709512052641446724162983201 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G034082P07AtanP4 * (q11EdgeS000G034082P07AtanDown ^ 2)) = N3.frac (139007612572699966054505160216994519494994355136294773050507473224481921860709512052641446724162983201) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (139007612572699966054505160216994519494994355136294773050507473224481921860709512052641446724162983201 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (139007612572699966054505160216994519494994355136294773050507473224481921860709512052641446724162983201 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G034082P07AtanP4 * (q11EdgeS000G034082P07AtanDown ^ 2)) = q11EdgeS000G034082P07AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G034082P07AtanDown ^ 2) 4 q11EdgeS000G034082P07AtanP4 q11EdgeS000G034082P07AtanP5 q11EdgeS000G034082P07AtanP4_exact hBridge19
private theorem root158SharedFracBridge_7d0a04ace31c9c4b : q11EdgeS000G034082P07AtanP6 = N3.frac (23531320627183876157289549410798460119665350736995790898564174210926597526101083696853834338782626179951900101694671432641) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS000G034082P07AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G034082P07AtanP6_exact : (q11EdgeS000G034082P07AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G034082P07AtanP6 := by
  have hBridge1 : q11EdgeS000G034082P07AtanP6 = N3.frac (23531320627183876157289549410798460119665350736995790898564174210926597526101083696853834338782626179951900101694671432641) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_7d0a04ace31c9c4b
  have hBridge2 : q11EdgeS000G034082P07AtanP5 = N3.frac (139007612572699966054505160216994519494994355136294773050507473224481921860709512052641446724162983201) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_4969c465e9b7d374
  have hBridge3 : q11EdgeS000G034082P07AtanDown = N3.frac (13010795729) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (13010795729 : Int) * (13010795729 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (169280805501764641441 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G034082P07AtanDown * q11EdgeS000G034082P07AtanDown) = N3.frac (169280805501764641441) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G034082P07AtanDown ^ 2) = (q11EdgeS000G034082P07AtanDown * q11EdgeS000G034082P07AtanDown) := pow_two q11EdgeS000G034082P07AtanDown
  have hBridge10 : (q11EdgeS000G034082P07AtanDown ^ 2) = N3.frac (169280805501764641441) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (139007612572699966054505160216994519494994355136294773050507473224481921860709512052641446724162983201 : Int) * (169280805501764641441 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (23531320627183876157289549410798460119665350736995790898564174210926597526101083696853834338782626179951900101694671432641 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G034082P07AtanP5 * (q11EdgeS000G034082P07AtanDown ^ 2)) = N3.frac (23531320627183876157289549410798460119665350736995790898564174210926597526101083696853834338782626179951900101694671432641) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (23531320627183876157289549410798460119665350736995790898564174210926597526101083696853834338782626179951900101694671432641 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (23531320627183876157289549410798460119665350736995790898564174210926597526101083696853834338782626179951900101694671432641 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G034082P07AtanP5 * (q11EdgeS000G034082P07AtanDown ^ 2)) = q11EdgeS000G034082P07AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G034082P07AtanDown ^ 2) 5 q11EdgeS000G034082P07AtanP5 q11EdgeS000G034082P07AtanP6 q11EdgeS000G034082P07AtanP5_exact hBridge19
def q11EdgeS000G034082P07AtanSeries : QI := ⟨((108969373486295216282599837393254525468062379895494898031530369327972988062596660699815965715317659013178126011106902173512354908279879681688316322578791 : Rat) / (45045 * 2 ^ 494)), ((108969373488390607225794313569163850117496216121625248472129730565466731430140244378366859480445032961570792686474978339146474718467326307427786494770841 : Rat) / (45045 * 2 ^ 494))⟩
def q11EdgeS000G034082P07AtanShifted : QI := ⟨((108969373486295216282599837393254525468062379895494898031530369327972988062596660699815965715317659013178126011106902173512354908279879681688316322578791 : Rat) / (45045 * 2 ^ 494)), ((108969373488390607225794313569163850117496216121625248472129730565466731430140244378366859480445032961570792686474978339146474718467326307427786494770841 : Rat) / (45045 * 2 ^ 494))⟩
def q11EdgeS000G034082P07AtanPositive : QI := ⟨((66947844589158287774705544176765530753664544316391721271473622474234193781113040711245113751366851152576874949945250848053967288915935775755542333162073975036993383563 : Rat) / (859165191650390625 * 2 ^ 494)), ((66947844589198254185432358409508795586828010223947640694355330715941175691202939909600403727744157959415600508991417577502670852512132636140595803185300187791968916341 : Rat) / (859165191650390625 * 2 ^ 494))⟩
def q11EdgeS000G034082P07AtanValue : QI := ⟨((837552228585 : Rat) / 549755813888), ((418776114293 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_3bf482e2fad1bb66 : q11EdgeS000G034082P07AtanSeries.lo = N3.frac (108969373486295216282599837393254525468062379895494898031530369327972988062596660699815965715317659013178126011106902173512354908279879681688316322578791) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G034082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_697bad482222fbb0 : q11EdgeS000G034082P07AtanSeries.hi = N3.frac (108969373488390607225794313569163850117496216121625248472129730565466731430140244378366859480445032961570792686474978339146474718467326307427786494770841) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G034082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G034082P07AtanSeries_exact : atser q11EdgeS000G034082P07AtanRatio = q11EdgeS000G034082P07AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G034082P07AtanRatio q11EdgeS000G034082P07AtanDown q11EdgeS000G034082P07AtanUp q11EdgeS000G034082P07AtanH0 q11EdgeS000G034082P07AtanP6 q11EdgeS000G034082P07AtanSeries
    q11EdgeS000G034082P07AtanDown_exact q11EdgeS000G034082P07AtanUp_exact q11EdgeS000G034082P07AtanH0_exact q11EdgeS000G034082P07AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G034082P07AtanDown = N3.frac (13010795729) (274877906944) := rfl
  have hBridge5 : q11EdgeS000G034082P07AtanUp = N3.frac (52043182917) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G034082P07AtanH0 = N3.frac (8526633040851621606327836708535724702419221965271710769244205610475206651140183688589764184258634041012372285703749733) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_a6d877a42507e34c
  have hBridge7 : q11EdgeS000G034082P07AtanP6 = N3.frac (23531320627183876157289549410798460119665350736995790898564174210926597526101083696853834338782626179951900101694671432641) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_7d0a04ace31c9c4b
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt10 : (0 : Int) * 274877906944 ≤ (13010795729 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13010795729 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G034082P07AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (13010795729 : Int) * (8526633040851621606327836708535724702419221965271710769244205610475206651140183688589764184258634041012372285703749733 : Int) * (((3465 * 2 ^ 418 : Nat) : Int) : Int) = (110938280750662560918334337221226024802155809113260160801005814914768656357047094915779169881669404812177784170992314785401290357 : Int) * 274877906944 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G034082P07AtanDown * q11EdgeS000G034082P07AtanH0) = N3.frac (110938280750662560918334337221226024802155809113260160801005814914768656357047094915779169881669404812177784170992314785401290357) (((3465 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (13010795729 : Int) * (23531320627183876157289549410798460119665350736995790898564174210926597526101083696853834338782626179951900101694671432641 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (306161205913893577204927801690351071404718774278191838514015830055935720225097945785297398552306531761521767268563696737863833990289 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G034082P07AtanDown * q11EdgeS000G034082P07AtanP6) = N3.frac (306161205913893577204927801690351071404718774278191838514015830055935720225097945785297398552306531761521767268563696737863833990289) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (306161205913893577204927801690351071404718774278191838514015830055935720225097945785297398552306531761521767268563696737863833990289 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (306161205913893577204927801690351071404718774278191838514015830055935720225097945785297398552306531761521767268563696737863833990289 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G034082P07AtanDown * q11EdgeS000G034082P07AtanP6) / (13 : Rat)) = N3.frac (306161205913893577204927801690351071404718774278191838514015830055935720225097945785297398552306531761521767268563696737863833990289) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((110938280750662560918334337221226024802155809113260160801005814914768656357047094915779169881669404812177784170992314785401290357 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (306161205913893577204927801690351071404718774278191838514015830055935720225097945785297398552306531761521767268563696737863833990289 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (108969373486295216282599837393254525468062379895494898031530369327972988062596660699815965715317659013178126011106902173512354908279879681688316322578791 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G034082P07AtanDown * q11EdgeS000G034082P07AtanH0) - ((q11EdgeS000G034082P07AtanDown * q11EdgeS000G034082P07AtanP6) / (13 : Rat))) = N3.frac (108969373486295216282599837393254525468062379895494898031530369327972988062596660699815965715317659013178126011106902173512354908279879681688316322578791) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((110938280750662560918334337221226024802155809113260160801005814914768656357047094915779169881669404812177784170992314785401290357 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (306161205913893577204927801690351071404718774278191838514015830055935720225097945785297398552306531761521767268563696737863833990289 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (108969373486295218404296994376537015498212045609627822866231475075842428964726362987450506875246423305289097978591167280858202079426298075084685875281561 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G034082P07AtanDown * q11EdgeS000G034082P07AtanH0) + ((q11EdgeS000G034082P07AtanDown * q11EdgeS000G034082P07AtanP6) / (13 : Rat))) = N3.frac (108969373486295218404296994376537015498212045609627822866231475075842428964726362987450506875246423305289097978591167280858202079426298075084685875281561) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((52043182917 : Int) * 274877906944 - (13010795729 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge43 : (q11EdgeS000G034082P07AtanUp - q11EdgeS000G034082P07AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((108969373486295218404296994376537015498212045609627822866231475075842428964726362987450506875246423305289097978591167280858202079426298075084685875281561 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 494 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (108969373488390607225794313569163850117496216121625248472129730565466731430140244378366859480445032961570792686474978339146474718467326307427786494770841 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G034082P07AtanDown * q11EdgeS000G034082P07AtanH0) + ((q11EdgeS000G034082P07AtanDown * q11EdgeS000G034082P07AtanP6) / (13 : Rat))) + (q11EdgeS000G034082P07AtanUp - q11EdgeS000G034082P07AtanDown)) = N3.frac (108969373488390607225794313569163850117496216121625248472129730565466731430140244378366859480445032961570792686474978339146474718467326307427786494770841) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G034082P07AtanSeries.lo = N3.frac (108969373486295216282599837393254525468062379895494898031530369327972988062596660699815965715317659013178126011106902173512354908279879681688316322578791) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_3bf482e2fad1bb66
  have hBridge52 : q11EdgeS000G034082P07AtanSeries.hi = N3.frac (108969373488390607225794313569163850117496216121625248472129730565466731430140244378366859480445032961570792686474978339146474718467326307427786494770841) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_697bad482222fbb0
  have hInt53 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (108969373486295216282599837393254525468062379895494898031530369327972988062596660699815965715317659013178126011106902173512354908279879681688316322578791 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (108969373486295216282599837393254525468062379895494898031530369327972988062596660699815965715317659013178126011106902173512354908279879681688316322578791 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G034082P07AtanDown * q11EdgeS000G034082P07AtanH0) - ((q11EdgeS000G034082P07AtanDown * q11EdgeS000G034082P07AtanP6) / (13 : Rat))) = q11EdgeS000G034082P07AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (108969373488390607225794313569163850117496216121625248472129730565466731430140244378366859480445032961570792686474978339146474718467326307427786494770841 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (108969373488390607225794313569163850117496216121625248472129730565466731430140244378366859480445032961570792686474978339146474718467326307427786494770841 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G034082P07AtanDown * q11EdgeS000G034082P07AtanH0) + ((q11EdgeS000G034082P07AtanDown * q11EdgeS000G034082P07AtanP6) / (13 : Rat))) + (q11EdgeS000G034082P07AtanUp - q11EdgeS000G034082P07AtanDown)) = q11EdgeS000G034082P07AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_8e469fa5c67d2078 : q11EdgeS000G034082P07AtanShifted.lo = N3.frac (108969373486295216282599837393254525468062379895494898031530369327972988062596660699815965715317659013178126011106902173512354908279879681688316322578791) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G034082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_034888d0125bed7d : q11EdgeS000G034082P07AtanShifted.hi = N3.frac (108969373488390607225794313569163850117496216121625248472129730565466731430140244378366859480445032961570792686474978339146474718467326307427786494770841) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G034082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G034082P07AtanShifted_exact : atanS q11EdgeS000G034082P07AtanReduced = q11EdgeS000G034082P07AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G034082P07AtanReduced q11EdgeS000G034082P07AtanRatio q11EdgeS000G034082P07AtanIndex q11EdgeS000G034082P07AtanSeries q11EdgeS000G034082P07AtanShifted
    q11EdgeS000G034082P07AtanIndex_exact q11EdgeS000G034082P07AtanRatio_exact q11EdgeS000G034082P07AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G034082P07AtanSeries.lo = N3.frac (108969373486295216282599837393254525468062379895494898031530369327972988062596660699815965715317659013178126011106902173512354908279879681688316322578791) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_3bf482e2fad1bb66
  have hBridge5 : q11EdgeS000G034082P07AtanSeries.hi = N3.frac (108969373488390607225794313569163850117496216121625248472129730565466731430140244378366859480445032961570792686474978339146474718467326307427786494770841) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_697bad482222fbb0
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (108969373486295216282599837393254525468062379895494898031530369327972988062596660699815965715317659013178126011106902173512354908279879681688316322578791 : Int) * 1) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (108969373486295216282599837393254525468062379895494898031530369327972988062596660699815965715317659013178126011106902173512354908279879681688316322578791 : Int) * 1 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G034082P07AtanSeries.lo) = N3.frac (108969373486295216282599837393254525468062379895494898031530369327972988062596660699815965715317659013178126011106902173512354908279879681688316322578791) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (108969373488390607225794313569163850117496216121625248472129730565466731430140244378366859480445032961570792686474978339146474718467326307427786494770841 : Int) * 1) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (108969373488390607225794313569163850117496216121625248472129730565466731430140244378366859480445032961570792686474978339146474718467326307427786494770841 : Int) * 1 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G034082P07AtanSeries.hi) = N3.frac (108969373488390607225794313569163850117496216121625248472129730565466731430140244378366859480445032961570792686474978339146474718467326307427786494770841) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G034082P07AtanShifted.lo = N3.frac (108969373486295216282599837393254525468062379895494898031530369327972988062596660699815965715317659013178126011106902173512354908279879681688316322578791) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_8e469fa5c67d2078
  have hBridge17 : q11EdgeS000G034082P07AtanShifted.hi = N3.frac (108969373488390607225794313569163850117496216121625248472129730565466731430140244378366859480445032961570792686474978339146474718467326307427786494770841) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_034888d0125bed7d
  have hInt18 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (108969373486295216282599837393254525468062379895494898031530369327972988062596660699815965715317659013178126011106902173512354908279879681688316322578791 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (108969373486295216282599837393254525468062379895494898031530369327972988062596660699815965715317659013178126011106902173512354908279879681688316322578791 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G034082P07AtanSeries.lo) = q11EdgeS000G034082P07AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (108969373488390607225794313569163850117496216121625248472129730565466731430140244378366859480445032961570792686474978339146474718467326307427786494770841 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (108969373488390607225794313569163850117496216121625248472129730565466731430140244378366859480445032961570792686474978339146474718467326307427786494770841 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G034082P07AtanSeries.hi) = q11EdgeS000G034082P07AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G034082P07AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_7ef164705dcbc320 : q11EdgeS000G034082P07AtanPositive.lo = N3.frac (66947844589158287774705544176765530753664544316391721271473622474234193781113040711245113751366851152576874949945250848053967288915935775755542333162073975036993383563) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G034082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0fbca9121dab8c74 : q11EdgeS000G034082P07AtanPositive.hi = N3.frac (66947844589198254185432358409508795586828010223947640694355330715941175691202939909600403727744157959415600508991417577502670852512132636140595803185300187791968916341) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G034082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G034082P07AtanPositive_exact : atanP q11EdgeS000G034082P07AtanMagnitude = q11EdgeS000G034082P07AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G034082P07AtanMagnitude q11EdgeS000G034082P07AtanReduced q11EdgeS000G034082P07AtanShifted q11EdgeS000G034082P07AtanPositive
    q11EdgeS000G034082P07AtanReduced_exact q11EdgeS000G034082P07AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G034082P07AtanMagnitude = N3.frac (200079171309446469587) (9470347240625000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (9470347240625000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9470347240624999999 rfl
  have hInt7 : (1 : Int) * 9470347240625000000 < (200079171309446469587 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 190608824068821469586 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G034082P07AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G034082P07AtanShifted.lo = N3.frac (108969373486295216282599837393254525468062379895494898031530369327972988062596660699815965715317659013178126011106902173512354908279879681688316322578791) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_8e469fa5c67d2078
  have hBridge24 : q11EdgeS000G034082P07AtanShifted.hi = N3.frac (108969373488390607225794313569163850117496216121625248472129730565466731430140244378366859480445032961570792686474978339146474718467326307427786494770841) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_034888d0125bed7d
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) - (108969373488390607225794313569163850117496216121625248472129730565466731430140244378366859480445032961570792686474978339146474718467326307427786494770841 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) = (66947844589158287774705544176765530753664544316391721271473622474234193781113040711245113751366851152576874949945250848053967288915935775755542333162073975036993383563 : Int) * 100000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G034082P07AtanShifted.hi) = N3.frac (66947844589158287774705544176765530753664544316391721271473622474234193781113040711245113751366851152576874949945250848053967288915935775755542333162073975036993383563) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) - (108969373486295216282599837393254525468062379895494898031530369327972988062596660699815965715317659013178126011106902173512354908279879681688316322578791 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) = (66947844589198254185432358409508795586828010223947640694355330715941175691202939909600403727744157959415600508991417577502670852512132636140595803185300187791968916341 : Int) * 200000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G034082P07AtanShifted.lo) = N3.frac (66947844589198254185432358409508795586828010223947640694355330715941175691202939909600403727744157959415600508991417577502670852512132636140595803185300187791968916341) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G034082P07AtanPositive.lo = N3.frac (66947844589158287774705544176765530753664544316391721271473622474234193781113040711245113751366851152576874949945250848053967288915935775755542333162073975036993383563) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_7ef164705dcbc320
  have hBridge46 : q11EdgeS000G034082P07AtanPositive.hi = N3.frac (66947844589198254185432358409508795586828010223947640694355330715941175691202939909600403727744157959415600508991417577502670852512132636140595803185300187791968916341) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_0fbca9121dab8c74
  have hInt47 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (66947844589158287774705544176765530753664544316391721271473622474234193781113040711245113751366851152576874949945250848053967288915935775755542333162073975036993383563 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) = (66947844589158287774705544176765530753664544316391721271473622474234193781113040711245113751366851152576874949945250848053967288915935775755542333162073975036993383563 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G034082P07AtanShifted.hi) = q11EdgeS000G034082P07AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (66947844589198254185432358409508795586828010223947640694355330715941175691202939909600403727744157959415600508991417577502670852512132636140595803185300187791968916341 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) = (66947844589198254185432358409508795586828010223947640694355330715941175691202939909600403727744157959415600508991417577502670852512132636140595803185300187791968916341 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G034082P07AtanShifted.lo) = q11EdgeS000G034082P07AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G034082P07AtanValue_exact : atanI q11EdgeS000G034082P07AtanArgument = q11EdgeS000G034082P07AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G034082P07AtanArgument q11EdgeS000G034082P07AtanMagnitude q11EdgeS000G034082P07AtanPositive q11EdgeS000G034082P07AtanValue
    q11EdgeS000G034082P07AtanMagnitude_exact q11EdgeS000G034082P07AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G034082P07AtanArgument = N3.frac (200079171309446469587) (9470347240625000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (9470347240625000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9470347240624999999 rfl
  have hInt7 : (0 : Int) * 9470347240625000000 ≤ (200079171309446469587 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 200079171309446469587 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G034082P07AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G034082P07AtanPositive.lo = N3.frac (66947844589158287774705544176765530753664544316391721271473622474234193781113040711245113751366851152576874949945250848053967288915935775755542333162073975036993383563) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_7ef164705dcbc320
  have hBridge10 : q11EdgeS000G034082P07AtanPositive.hi = N3.frac (66947844589198254185432358409508795586828010223947640694355330715941175691202939909600403727744157959415600508991417577502670852512132636140595803185300187791968916341) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_0fbca9121dab8c74
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1675104457170 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) ≤ (66947844589158287774705544176765530753664544316391721271473622474234193781113040711245113751366851152576874949945250848053967288915935775755542333162073975036993383563 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 35843374990451030851439281927546607754703829744935437024461317944492461584715014958090739008917610710840624066947054554455488764860554915351500369051384978296052645888 rfl
  have hInt13 : (66947844589158287774705544176765530753664544316391721271473622474234193781113040711245113751366851152576874949945250848053967288915935775755542333162073975036993383563 : Int) * 1099511627776 < ((1675104457170 : Int)+1) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 8100113587356428543118232827463759821060421297671945941304533694984060282515092028884007369987075489438877218166620860646215630287426588280324936548615021703947354111 rfl
  have hBridge14 : (rdn q11EdgeS000G034082P07AtanPositive.lo) = N3.frac (1675104457170) 1099511627776 := root129_rdn_cert (1675104457170 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1675104457172 : Int)-1) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) < (66947844589198254185432358409508795586828010223947640694355330715941175691202939909600403727744157959415600508991417577502670852512132636140595803185300187791968916341 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 35843419727247275751193401784755707689629681099289583593453999092146685796867291878225187364224872650747505411071629441900130694623324377754348776746226466087675887615 rfl
  have hInt17 : (66947844589198254185432358409508795586828010223947640694355330715941175691202939909600403727744157959415600508991417577502670852512132636140595803185300187791968916341 : Int) * 1099511627776 ≤ (1675104457172 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 8100068850560183643364112970254659886134569943317799372311852547329836070362815108749559014679813549531995874042045973201573700524657125877476528853773533912324112384 rfl
  have hBridge18 : (rup q11EdgeS000G034082P07AtanPositive.hi) = N3.frac (1675104457172) 1099511627776 := root129_rup_cert (1675104457172 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G034082P07AtanValue.lo = N3.frac (837552228585) (549755813888) := rfl
  have hBridge20 : q11EdgeS000G034082P07AtanValue.hi = N3.frac (418776114293) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1675104457170 : Int) * 549755813888 = (837552228585 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G034082P07AtanPositive.lo) = q11EdgeS000G034082P07AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1675104457172 : Int) * 274877906944 = (418776114293 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G034082P07AtanPositive.hi) = q11EdgeS000G034082P07AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G034082P07 : EV := ⟨⟨((-957024230425 : Rat) / 1099511627776), ((-957024230423 : Rat) / 1099511627776)⟩, ⟨((544642060965 : Rat) / 2199023255552), ((544642060967 : Rat) / 2199023255552)⟩, ⟨((837552228585 : Rat) / 549755813888), ((418776114293 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS000G034082P07AtU_exact : edge q11EdgeS000G034082P07U q11EdgeS000G034082Y = q11EdgeS000G034082P07 := by
  refine q11Edge082_exact q11EdgeS000G034082P07U q11EdgeS000G034082Y q11EdgeS000G034082P07LogArgument q11EdgeS000G034082P07AtanArgument q11EdgeS000G034082P07LogValue q11EdgeS000G034082P07AtanValue q11EdgeS000G034082P07
    q11EdgeS000G034082P07LogArgument_exact q11EdgeS000G034082P07AtanArgument_exact q11EdgeS000G034082P07LogValue_exact q11EdgeS000G034082P07AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G034082P07U = N3.frac (200079171309446469587) (156359456313169330625) := rfl
  have hBridge5 : q11EdgeS000G034082Y = N3.frac (15152555585000000) (250175130101070929) := rfl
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
  have hInt17 : 0 < (156359456313169330625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 156359456313169330624 rfl
  have hInt18 : (0 : Int) * 156359456313169330625 ≤ (200079171309446469587 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 200079171309446469587 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G034082P07U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (250175130101070929 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250175130101070928 rfl
  have hInt22 : (0 : Int) * 250175130101070929 ≤ (15152555585000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15152555585000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G034082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G034082P07LogValue.lo = N3.frac (544642060965) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G034082P07LogValue.hi = N3.frac (544642060967) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (544642060965 : Int) * (2199023255552 : Int) = (544642060965 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G034082P07LogValue.lo) = N3.frac (544642060965) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (544642060967 : Int) * (2199023255552 : Int) = (544642060967 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G034082P07LogValue.hi) = N3.frac (544642060967) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G034082P07AtanValue.lo = N3.frac (837552228585) (549755813888) := rfl
  have hBridge37 : q11EdgeS000G034082P07AtanValue.hi = N3.frac (418776114293) (274877906944) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((544642060965 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1654381194587 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G034082P07LogValue.lo) - (1 : Rat)) = N3.frac (-1654381194587) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (156359456313169330625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (343838080658126340682028154880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (200079171309446469587 : Int) * (-1654381194587 : Int) * (343838080658126340682028154880000 : Int) = (-331007218442899067393070824525569 : Int) * 156359456313169330625 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G034082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G034082P07LogValue.lo) - (1 : Rat))) = N3.frac (-331007218442899067393070824525569) (343838080658126340682028154880000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (250175130101070929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2148988004113289629262675968 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (15152555585000000 : Int) * (837552228585 : Int) * (2148988004113289629262675968 : Int) = (198297760921481849956640625 : Int) * 250175130101070929 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS000G034082Y * q11EdgeS000G034082P07AtanValue.lo) = N3.frac (198297760921481849956640625) (2148988004113289629262675968) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (343838080658126340682028154880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2148988004113289629262675968 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (343838080658126340682028154880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-331007218442899067393070824525569 : Int) * 2148988004113289629262675968 + (198297760921481849956640625 : Int) * 343838080658126340682028154880000) * (343838080658126340682028154880000 : Int) = (-299279576695461971400008324525569 : Int) * 343838080658126340682028154880000 * 2148988004113289629262675968 := rfl
  have hBridge57 : ((q11EdgeS000G034082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G034082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS000G034082Y * q11EdgeS000G034082P07AtanValue.lo)) = N3.frac (-299279576695461971400008324525569) (343838080658126340682028154880000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((544642060967 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1654381194585 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G034082P07LogValue.hi) - (1 : Rat)) = N3.frac (-1654381194585) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (156359456313169330625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (68767616131625268136405630976000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (200079171309446469587 : Int) * (-1654381194585 : Int) * (68767616131625268136405630976000 : Int) = (-66201443688499781810090386317279 : Int) * 156359456313169330625 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G034082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G034082P07LogValue.hi) - (1 : Rat))) = N3.frac (-66201443688499781810090386317279) (68767616131625268136405630976000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (250175130101070929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1074494002056644814631337984 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (15152555585000000 : Int) * (418776114293 : Int) * (1074494002056644814631337984 : Int) = (99148880460859304318828125 : Int) * 250175130101070929 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS000G034082Y * q11EdgeS000G034082P07AtanValue.hi) = N3.frac (99148880460859304318828125) (1074494002056644814631337984) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (68767616131625268136405630976000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1074494002056644814631337984 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (68767616131625268136405630976000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-66201443688499781810090386317279 : Int) * 1074494002056644814631337984 + (99148880460859304318828125 : Int) * 68767616131625268136405630976000) * (68767616131625268136405630976000 : Int) = (-59855915339004786333685386317279 : Int) * 68767616131625268136405630976000 * 1074494002056644814631337984 := rfl
  have hBridge77 : ((q11EdgeS000G034082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G034082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS000G034082Y * q11EdgeS000G034082P07AtanValue.hi)) = N3.frac (-59855915339004786333685386317279) (68767616131625268136405630976000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (343838080658126340682028154880000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-957024230425 : Int) * 343838080658126340682028154880000 ≤ (-299279576695461971400008324525569 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 112811507310254033155874101395456 rfl
  have hInt80 : (-299279576695461971400008324525569 : Int) * 1099511627776 < ((-957024230425 : Int)+1) * 343838080658126340682028154880000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 231026573347872307526154053484543 rfl
  have hBridge81 : (rdn ((q11EdgeS000G034082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G034082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS000G034082Y * q11EdgeS000G034082P07AtanValue.lo))) = N3.frac (-957024230425) 1099511627776 := root129_rdn_cert (-957024230425 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (68767616131625268136405630976000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-957024230423 : Int)-1) * 68767616131625268136405630976000 < (-59855915339004786333685386317279 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50120640990749431531704728682495 rfl
  have hInt84 : (-59855915339004786333685386317279 : Int) * 1099511627776 ≤ (-957024230423 : Int) * 68767616131625268136405630976000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18646975140875836604700902293504 rfl
  have hBridge85 : (rup ((q11EdgeS000G034082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G034082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS000G034082Y * q11EdgeS000G034082P07AtanValue.hi))) = N3.frac (-957024230423) 1099511627776 := root129_rup_cert (-957024230423 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G034082P07.g.lo = N3.frac (-957024230425) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-957024230425 : Int) * 1099511627776 = (-957024230425 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G034082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G034082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS000G034082Y * q11EdgeS000G034082P07AtanValue.lo))) = q11EdgeS000G034082P07.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G034082P07.g.hi = N3.frac (-957024230423) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-957024230423 : Int) * 1099511627776 = (-957024230423 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G034082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G034082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS000G034082Y * q11EdgeS000G034082P07AtanValue.hi))) = q11EdgeS000G034082P07.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G034082P07.l.lo = N3.frac (544642060965) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (544642060965 : Int) * 2199023255552 = (544642060965 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G034082P07LogValue.lo) = q11EdgeS000G034082P07.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G034082P07.l.hi = N3.frac (544642060967) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (544642060967 : Int) * 2199023255552 = (544642060967 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G034082P07LogValue.hi) = q11EdgeS000G034082P07.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G034082P07.a.lo = N3.frac (837552228585) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (837552228585 : Int) * 549755813888 = (837552228585 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS000G034082P07AtanValue.lo = q11EdgeS000G034082P07.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G034082P07.a.hi = N3.frac (418776114293) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (418776114293 : Int) * 274877906944 = (418776114293 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS000G034082P07AtanValue.hi = q11EdgeS000G034082P07.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G034082P07_exact : edge (q11EdgeS000G034082X - pinnedEdge 7) q11EdgeS000G034082Y = q11EdgeS000G034082P07 := by
  rw [q11EdgeS000G034082P07U_exact]
  exact q11EdgeS000G034082P07AtU_exact

end Li2Lean.P0.Q11Data
end
