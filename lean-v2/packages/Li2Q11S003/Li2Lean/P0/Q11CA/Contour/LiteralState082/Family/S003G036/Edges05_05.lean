/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S003G036.Coordinates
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
def q11EdgeS003G036082P05U : Rat := ((57742487383038504637 : Rat) / 41089250991964002500)
def q11EdgeS003G036082P05LogArgument : Rat := ((3749370039686549392215461097549070501769 : Rat) / 1688326547080614763438832255820006250000)
def q11EdgeS003G036082P05AtanArgument : Rat := ((57742487383038504637 : Rat) / 20375848215625000000)
theorem q11EdgeS003G036082P05U_exact : q11EdgeS003G036082X - pinnedEdge 5 = q11EdgeS003G036082P05U := by
  have hBridge1 : q11EdgeS003G036082X = N3.frac (187391164002014013649) (82178501983928005000) := rfl
  have hBridge2 : pinnedEdge 5 = N3.frac (28) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (82178501983928005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (41089250991964002500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((187391164002014013649 : Int) * 32 - (28 : Int) * 82178501983928005000) * (41089250991964002500 : Int) = (57742487383038504637 : Int) * 82178501983928005000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G036082X - pinnedEdge 5) = N3.frac (57742487383038504637) (41089250991964002500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G036082P05U = N3.frac (57742487383038504637) (41089250991964002500) := rfl
  have hInt9 : (41089250991964002500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (41089250991964002500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (57742487383038504637 : Int) * 41089250991964002500 = (57742487383038504637 : Int) * 41089250991964002500 := rfl
  have hBridge12 : (q11EdgeS003G036082X - pinnedEdge 5) = q11EdgeS003G036082P05U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G036082P05LogArgument_exact : q11EdgeS003G036082P05U ^ 2 + q11EdgeS003G036082Y ^ 2 = q11EdgeS003G036082P05LogArgument := by
  have hBridge1 : q11EdgeS003G036082P05U = N3.frac (57742487383038504637) (41089250991964002500) := rfl
  have hInt2 : (41089250991964002500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (41089250991964002500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1688326547080614763438832255820006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (57742487383038504637 : Int) * (57742487383038504637 : Int) * (1688326547080614763438832255820006250000 : Int) = (3334194849180360895721320472549070501769 : Int) * 41089250991964002500 * 41089250991964002500 := rfl
  have hBridge6 : (q11EdgeS003G036082P05U * q11EdgeS003G036082P05U) = N3.frac (3334194849180360895721320472549070501769) (1688326547080614763438832255820006250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G036082P05U ^ 2) = (q11EdgeS003G036082P05U * q11EdgeS003G036082P05U) := pow_two q11EdgeS003G036082P05U
  have hBridge8 : (q11EdgeS003G036082P05U ^ 2) = N3.frac (3334194849180360895721320472549070501769) (1688326547080614763438832255820006250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G036082Y = N3.frac (8150339286250000) (16435700396785601) := rfl
  have hInt10 : (16435700396785601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (16435700396785601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (270132247532898362150213160931201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8150339286250000 : Int) * (8150339286250000 : Int) * (270132247532898362150213160931201 : Int) = (66428030480990159439062500000000 : Int) * 16435700396785601 * 16435700396785601 := rfl
  have hBridge14 : (q11EdgeS003G036082Y * q11EdgeS003G036082Y) = N3.frac (66428030480990159439062500000000) (270132247532898362150213160931201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G036082Y ^ 2) = (q11EdgeS003G036082Y * q11EdgeS003G036082Y) := pow_two q11EdgeS003G036082Y
  have hBridge16 : (q11EdgeS003G036082Y ^ 2) = N3.frac (66428030480990159439062500000000) (270132247532898362150213160931201) := hBridge15.trans hBridge14
  have hInt17 : (1688326547080614763438832255820006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (270132247532898362150213160931201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1688326547080614763438832255820006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((3334194849180360895721320472549070501769 : Int) * 270132247532898362150213160931201 + (66428030480990159439062500000000 : Int) * 1688326547080614763438832255820006250000) * (1688326547080614763438832255820006250000 : Int) = (3749370039686549392215461097549070501769 : Int) * 1688326547080614763438832255820006250000 * 270132247532898362150213160931201 := rfl
  have hBridge21 : ((q11EdgeS003G036082P05U ^ 2) + (q11EdgeS003G036082Y ^ 2)) = N3.frac (3749370039686549392215461097549070501769) (1688326547080614763438832255820006250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G036082P05LogArgument = N3.frac (3749370039686549392215461097549070501769) (1688326547080614763438832255820006250000) := rfl
  have hInt23 : (1688326547080614763438832255820006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1688326547080614763438832255820006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3749370039686549392215461097549070501769 : Int) * 1688326547080614763438832255820006250000 = (3749370039686549392215461097549070501769 : Int) * 1688326547080614763438832255820006250000 := rfl
  have hBridge26 : ((q11EdgeS003G036082P05U ^ 2) + (q11EdgeS003G036082Y ^ 2)) = q11EdgeS003G036082P05LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G036082P05AtanArgument_exact : q11EdgeS003G036082P05U / q11EdgeS003G036082Y = q11EdgeS003G036082P05AtanArgument := by
  have hBridge1 : q11EdgeS003G036082P05U = N3.frac (57742487383038504637) (41089250991964002500) := rfl
  have hBridge2 : q11EdgeS003G036082Y = N3.frac (8150339286250000) (16435700396785601) := rfl
  have hInt3 : (41089250991964002500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (16435700396785601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (20375848215625000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8150339286250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (57742487383038504637 : Int) * 16435700396785601 * (20375848215625000000 : Int) = (57742487383038504637 : Int) * 41089250991964002500 * (8150339286250000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G036082P05U / q11EdgeS003G036082Y) = N3.frac (57742487383038504637) (20375848215625000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G036082P05AtanArgument = N3.frac (57742487383038504637) (20375848215625000000) := rfl
  have hInt10 : (20375848215625000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (20375848215625000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (57742487383038504637 : Int) * 20375848215625000000 = (57742487383038504637 : Int) * 20375848215625000000 := rfl
  have hBridge13 : (q11EdgeS003G036082P05U / q11EdgeS003G036082Y) = q11EdgeS003G036082P05AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G036082P05LogK : Int := 1
def q11EdgeS003G036082P05LogDown : Rat := ((1220876365001 : Rat) / 1099511627776)
def q11EdgeS003G036082P05LogUp : Rat := ((610438182501 : Rat) / 549755813888)
def q11EdgeS003G036082P05LogY : Rat := ((121364737225 : Rat) / 2320387992777)
theorem q11EdgeS003G036082P05LogK_exact : logRed q11EdgeS003G036082P05LogArgument = q11EdgeS003G036082P05LogK := by
  have hBridge1 : q11EdgeS003G036082P05LogArgument = N3.frac (3749370039686549392215461097549070501769) (1688326547080614763438832255820006250000) := rfl
  have hInt2 : (1688326547080614763438832255820006250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (306791762092754997879430013421570272329 : Int) * 3749370039686549392215461097549070501769 + (-681311232831248895806898909083181305281 : Int) * 1688326547080614763438832255820006250000 = 1 := rfl
  have hBridge4 : q11EdgeS003G036082P05LogArgument.num = (3749370039686549392215461097549070501769 : Int) ∧ q11EdgeS003G036082P05LogArgument.den = (1688326547080614763438832255820006250000 : Nat) := N3.canonical hInt2 (306791762092754997879430013421570272329) (-681311232831248895806898909083181305281) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 131 ≤ 3749370039686549392215461097549070501769 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (3749370039686549392215461097549070501769 : Nat) < 2 ^ (131 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 3749370039686549392215461097549070501769 = 131 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 130 ≤ 1688326547080614763438832255820006250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1688326547080614763438832255820006250000 : Nat) < 2 ^ (130 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1688326547080614763438832255820006250000 = 130 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (1688326547080614763438832255820006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3376653094161229526877664511640012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3749370039686549392215461097549070501769 : Int) * 1 * (3376653094161229526877664511640012500000 : Int) = (3749370039686549392215461097549070501769 : Int) * 1688326547080614763438832255820006250000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS003G036082P05LogArgument / pow2z (1 : Int)) = N3.frac (3749370039686549392215461097549070501769) (3376653094161229526877664511640012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (3376653094161229526877664511640012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3376653094161229526877664511640012499999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (3749370039686549392215461097549070501769 : Int) * 3 ≤ (4 : Int) * 3376653094161229526877664511640012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2258502257585269930864274753912838494693 rfl
  have hBridge42 : (q11EdgeS003G036082P05LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (3376653094161229526877664511640012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3376653094161229526877664511640012499999 rfl
  have hInt45 : (2 : Int) * 3376653094161229526877664511640012500000 ≤ (3749370039686549392215461097549070501769 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4494803930737189122891054269367186505307 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G036082P05LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (131 : Int) - 130 = 1 := rfl
  have he : (Nat.log2 q11EdgeS003G036082P05LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G036082P05LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 3749370039686549392215461097549070501769 : Int) - (Nat.log2 1688326547080614763438832255820006250000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G036082P05LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS003G036082P05LogDown_exact : rdn (q11EdgeS003G036082P05LogArgument / pow2z q11EdgeS003G036082P05LogK) = q11EdgeS003G036082P05LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G036082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS003G036082P05LogK]
  have hBridge8 : pow2z q11EdgeS003G036082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G036082P05LogArgument = N3.frac (3749370039686549392215461097549070501769) (1688326547080614763438832255820006250000) := rfl
  have hInt10 : (1688326547080614763438832255820006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3376653094161229526877664511640012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3749370039686549392215461097549070501769 : Int) * 1 * (3376653094161229526877664511640012500000 : Int) = (3749370039686549392215461097549070501769 : Int) * 1688326547080614763438832255820006250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS003G036082P05LogArgument / pow2z q11EdgeS003G036082P05LogK) = N3.frac (3749370039686549392215461097549070501769) (3376653094161229526877664511640012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3376653094161229526877664511640012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1220876365001 : Int) * 3376653094161229526877664511640012500000 ≤ (3749370039686549392215461097549070501769 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1382361248211016093145717369615765035744 rfl
  have hInt18 : (3749370039686549392215461097549070501769 : Int) * 1099511627776 < ((1220876365001 : Int)+1) * 3376653094161229526877664511640012500000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1994291845950213433731947142024247464255 rfl
  have hBridge19 : (rdn (q11EdgeS003G036082P05LogArgument / pow2z q11EdgeS003G036082P05LogK)) = N3.frac (1220876365001) 1099511627776 := root129_rdn_cert (1220876365001 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G036082P05LogDown = N3.frac (1220876365001) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1220876365001 : Int) * 1099511627776 = (1220876365001 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G036082P05LogArgument / pow2z q11EdgeS003G036082P05LogK)) = q11EdgeS003G036082P05LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G036082P05LogUp_exact : rup (q11EdgeS003G036082P05LogArgument / pow2z q11EdgeS003G036082P05LogK) = q11EdgeS003G036082P05LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G036082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS003G036082P05LogK]
  have hBridge8 : pow2z q11EdgeS003G036082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G036082P05LogArgument = N3.frac (3749370039686549392215461097549070501769) (1688326547080614763438832255820006250000) := rfl
  have hInt10 : (1688326547080614763438832255820006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3376653094161229526877664511640012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3749370039686549392215461097549070501769 : Int) * 1 * (3376653094161229526877664511640012500000 : Int) = (3749370039686549392215461097549070501769 : Int) * 1688326547080614763438832255820006250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS003G036082P05LogArgument / pow2z q11EdgeS003G036082P05LogK) = N3.frac (3749370039686549392215461097549070501769) (3376653094161229526877664511640012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3376653094161229526877664511640012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1220876365002 : Int)-1) * 3376653094161229526877664511640012500000 < (3749370039686549392215461097549070501769 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1382361248211016093145717369615765035743 rfl
  have hInt18 : (3749370039686549392215461097549070501769 : Int) * 1099511627776 ≤ (1220876365002 : Int) * 3376653094161229526877664511640012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1994291845950213433731947142024247464256 rfl
  have hBridge19 : (rup (q11EdgeS003G036082P05LogArgument / pow2z q11EdgeS003G036082P05LogK)) = N3.frac (1220876365002) 1099511627776 := root129_rup_cert (1220876365002 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G036082P05LogUp = N3.frac (610438182501) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1220876365002 : Int) * 549755813888 = (610438182501 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G036082P05LogArgument / pow2z q11EdgeS003G036082P05LogK)) = q11EdgeS003G036082P05LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G036082P05LogY_exact : logCoordinate q11EdgeS003G036082P05LogDown = q11EdgeS003G036082P05LogY := by
  have hBridge1 : q11EdgeS003G036082P05LogDown = N3.frac (1220876365001) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1220876365001 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (121364737225 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G036082P05LogDown - (1 : Rat)) = N3.frac (121364737225) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1220876365001 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2320387992777 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G036082P05LogDown + (1 : Rat)) = N3.frac (2320387992777) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2320387992777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2320387992777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (121364737225 : Int) * 1099511627776 * (2320387992777 : Int) = (121364737225 : Int) * 1099511627776 * (2320387992777 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G036082P05LogDown - (1 : Rat)) / (q11EdgeS003G036082P05LogDown + (1 : Rat))) = N3.frac (121364737225) (2320387992777) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G036082P05LogDown = ((q11EdgeS003G036082P05LogDown - (1 : Rat)) / (q11EdgeS003G036082P05LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G036082P05LogDown = N3.frac (121364737225) (2320387992777) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G036082P05LogY = N3.frac (121364737225) (2320387992777) := rfl
  have hInt23 : (2320387992777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2320387992777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (121364737225 : Int) * 2320387992777 = (121364737225 : Int) * 2320387992777 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G036082P05LogDown = q11EdgeS003G036082P05LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G036082P05LogH0 : Rat := ((116244406464782767706894962291486436382460389091174932081099620759328170574826903375265746277378301459959332189548918091424116 : Rat) / 116138326884531884898422006798735929894723477545236035696843988055805853731387144137671548476655066335319300001093343622640991)
def q11EdgeS003G036082P05LogH1 : Rat := ((7201894460857111193703824202094846042600261748503430662620651751167743864980876894850855947386629893 : Rat) / 21570208658266785493827720897015877535226722536407385471678847758445663382409590480221610027219653679)
def q11EdgeS003G036082P05LogH2 : Rat := ((4014049638726013964851864175439216587468412887772800814698843913892271430176 : Rat) / 20031023092994799835652543457169629583423729482828421105167260018721542197755)
def q11EdgeS003G036082P05LogH3 : Rat := ((106521927904918429526803075547316667901615554417117 : Rat) / 744066768215178944551794258364851052895868619802319)
def q11EdgeS003G036082P05LogH4 : Rat := ((2198472940823543138970172 : Rat) / 19742068269086808348629673)
def q11EdgeS003G036082P05LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G036082P05LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G036082P05LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G036082P05LogP1 : Rat := ((14729399441693300700625 : Rat) / 5384200437023675004171729)
def q11EdgeS003G036082P05LogP2 : Rat := ((216955207912954918385942232562737115875390625 : Rat) / 28989614346045932904615360715513677385553322849441)
def q11EdgeS003G036082P05LogP3 : Rat := ((3195619918305532149182392331498885515991453229235740755508056640625 : Rat) / 156085894231128310407682156809113996753951138827234450170134493652375653489)
def q11EdgeS003G036082P05LogP4 : Rat := ((47069562240553496433667088916463985635709312340126103906742344952502815387402496337890625 : Rat) / 840397739932472162097183931052566657216625553366521511883591471108272599314659369359283507554012481)
def q11EdgeS003G036082P05LogP5 : Rat := ((693306383786756738380139296931516757303037428159965039017724998013820157935058162256701900504074192047119140625 : Rat) / 4524869878618125385652805459691010255638577047216988403773142391784643651872226394974216174415132454622829870172467933349649)
def q11EdgeS003G036082P05LogP6 : Rat := ((10211986662271055967126550593040606342449207642423590638671123640962982947479735658375476248931044381282606993595523893833160400390625 : Rat) / 24362806377930973970805443698707367069602885387037440431757013301778912523109346199378543967100710096001793385099116709077243629383385419199797873121)
theorem q11EdgeS003G036082P05LogH6_exact : hsum (q11EdgeS003G036082P05LogY ^ 2) 6 0 = q11EdgeS003G036082P05LogH6 := by
  have hBridge1 : q11EdgeS003G036082P05LogY = N3.frac (121364737225) (2320387992777) := rfl
  have hInt2 : (2320387992777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2320387992777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5384200437023675004171729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (121364737225 : Int) * (121364737225 : Int) * (5384200437023675004171729 : Int) = (14729399441693300700625 : Int) * 2320387992777 * 2320387992777 := rfl
  have hBridge6 : (q11EdgeS003G036082P05LogY * q11EdgeS003G036082P05LogY) = N3.frac (14729399441693300700625) (5384200437023675004171729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G036082P05LogY ^ 2) = (q11EdgeS003G036082P05LogY * q11EdgeS003G036082P05LogY) := pow_two q11EdgeS003G036082P05LogY
  have hBridge8 : (q11EdgeS003G036082P05LogY ^ 2) = N3.frac (14729399441693300700625) (5384200437023675004171729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G036082P05LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G036082P05LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G036082P05LogH5_exact : hsum (q11EdgeS003G036082P05LogY ^ 2) 5 1 = q11EdgeS003G036082P05LogH5 := by
  have hBridge1 : q11EdgeS003G036082P05LogY = N3.frac (121364737225) (2320387992777) := rfl
  have hInt2 : (2320387992777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2320387992777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5384200437023675004171729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (121364737225 : Int) * (121364737225 : Int) * (5384200437023675004171729 : Int) = (14729399441693300700625 : Int) * 2320387992777 * 2320387992777 := rfl
  have hBridge6 : (q11EdgeS003G036082P05LogY * q11EdgeS003G036082P05LogY) = N3.frac (14729399441693300700625) (5384200437023675004171729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G036082P05LogY ^ 2) = (q11EdgeS003G036082P05LogY * q11EdgeS003G036082P05LogY) := pow_two q11EdgeS003G036082P05LogY
  have hBridge8 : (q11EdgeS003G036082P05LogY ^ 2) = N3.frac (14729399441693300700625) (5384200437023675004171729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G036082P05LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G036082P05LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5384200437023675004171729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (14729399441693300700625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5384200437023675004171729 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G036082P05LogY ^ 2) * q11EdgeS003G036082P05LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G036082P05LogY ^ 2) * q11EdgeS003G036082P05LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G036082P05LogY ^ 2) * q11EdgeS003G036082P05LogH6)) = q11EdgeS003G036082P05LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G036082P05LogY ^ 2) 5 0 q11EdgeS003G036082P05LogH6 q11EdgeS003G036082P05LogH5 q11EdgeS003G036082P05LogH6_exact hBridge32
theorem q11EdgeS003G036082P05LogH4_exact : hsum (q11EdgeS003G036082P05LogY ^ 2) 4 2 = q11EdgeS003G036082P05LogH4 := by
  have hBridge1 : q11EdgeS003G036082P05LogY = N3.frac (121364737225) (2320387992777) := rfl
  have hInt2 : (2320387992777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2320387992777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5384200437023675004171729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (121364737225 : Int) * (121364737225 : Int) * (5384200437023675004171729 : Int) = (14729399441693300700625 : Int) * 2320387992777 * 2320387992777 := rfl
  have hBridge6 : (q11EdgeS003G036082P05LogY * q11EdgeS003G036082P05LogY) = N3.frac (14729399441693300700625) (5384200437023675004171729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G036082P05LogY ^ 2) = (q11EdgeS003G036082P05LogY * q11EdgeS003G036082P05LogY) := pow_two q11EdgeS003G036082P05LogY
  have hBridge8 : (q11EdgeS003G036082P05LogY ^ 2) = N3.frac (14729399441693300700625) (5384200437023675004171729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G036082P05LogH4 = N3.frac (2198472940823543138970172) (19742068269086808348629673) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G036082P05LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5384200437023675004171729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (59226204807260425045889019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (14729399441693300700625 : Int) * (1 : Int) * (59226204807260425045889019 : Int) = (14729399441693300700625 : Int) * 5384200437023675004171729 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G036082P05LogY ^ 2) * q11EdgeS003G036082P05LogH5) = N3.frac (14729399441693300700625) (59226204807260425045889019) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (59226204807260425045889019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (19742068269086808348629673 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 59226204807260425045889019 + (14729399441693300700625 : Int) * 9) * (19742068269086808348629673 : Int) = (2198472940823543138970172 : Int) * 9 * 59226204807260425045889019 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G036082P05LogY ^ 2) * q11EdgeS003G036082P05LogH5)) = N3.frac (2198472940823543138970172) (19742068269086808348629673) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (19742068269086808348629673 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (19742068269086808348629673 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2198472940823543138970172 : Int) * 19742068269086808348629673 = (2198472940823543138970172 : Int) * 19742068269086808348629673 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G036082P05LogY ^ 2) * q11EdgeS003G036082P05LogH5)) = q11EdgeS003G036082P05LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G036082P05LogY ^ 2) 4 1 q11EdgeS003G036082P05LogH5 q11EdgeS003G036082P05LogH4 q11EdgeS003G036082P05LogH5_exact hBridge32
theorem q11EdgeS003G036082P05LogH3_exact : hsum (q11EdgeS003G036082P05LogY ^ 2) 3 3 = q11EdgeS003G036082P05LogH3 := by
  have hBridge1 : q11EdgeS003G036082P05LogY = N3.frac (121364737225) (2320387992777) := rfl
  have hInt2 : (2320387992777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2320387992777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5384200437023675004171729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (121364737225 : Int) * (121364737225 : Int) * (5384200437023675004171729 : Int) = (14729399441693300700625 : Int) * 2320387992777 * 2320387992777 := rfl
  have hBridge6 : (q11EdgeS003G036082P05LogY * q11EdgeS003G036082P05LogY) = N3.frac (14729399441693300700625) (5384200437023675004171729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G036082P05LogY ^ 2) = (q11EdgeS003G036082P05LogY * q11EdgeS003G036082P05LogY) := pow_two q11EdgeS003G036082P05LogY
  have hBridge8 : (q11EdgeS003G036082P05LogY ^ 2) = N3.frac (14729399441693300700625) (5384200437023675004171729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G036082P05LogH3 = N3.frac (106521927904918429526803075547316667901615554417117) (744066768215178944551794258364851052895868619802319) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G036082P05LogH4 = N3.frac (2198472940823543138970172) (19742068269086808348629673) := rfl
  have hInt19 : (5384200437023675004171729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (19742068269086808348629673 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (106295252602168420650256322623550150413695517114617 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (14729399441693300700625 : Int) * (2198472940823543138970172 : Int) * (106295252602168420650256322623550150413695517114617 : Int) = (32382186107144125220964703395216783988576757500 : Int) * 5384200437023675004171729 * 19742068269086808348629673 := rfl
  have hBridge23 : ((q11EdgeS003G036082P05LogY ^ 2) * q11EdgeS003G036082P05LogH4) = N3.frac (32382186107144125220964703395216783988576757500) (106295252602168420650256322623550150413695517114617) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (106295252602168420650256322623550150413695517114617 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (744066768215178944551794258364851052895868619802319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 106295252602168420650256322623550150413695517114617 + (32382186107144125220964703395216783988576757500 : Int) * 7) * (744066768215178944551794258364851052895868619802319 : Int) = (106521927904918429526803075547316667901615554417117 : Int) * 7 * 106295252602168420650256322623550150413695517114617 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G036082P05LogY ^ 2) * q11EdgeS003G036082P05LogH4)) = N3.frac (106521927904918429526803075547316667901615554417117) (744066768215178944551794258364851052895868619802319) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (744066768215178944551794258364851052895868619802319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (744066768215178944551794258364851052895868619802319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (106521927904918429526803075547316667901615554417117 : Int) * 744066768215178944551794258364851052895868619802319 = (106521927904918429526803075547316667901615554417117 : Int) * 744066768215178944551794258364851052895868619802319 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G036082P05LogY ^ 2) * q11EdgeS003G036082P05LogH4)) = q11EdgeS003G036082P05LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G036082P05LogY ^ 2) 3 2 q11EdgeS003G036082P05LogH4 q11EdgeS003G036082P05LogH3 q11EdgeS003G036082P05LogH4_exact hBridge32
theorem q11EdgeS003G036082P05LogH2_exact : hsum (q11EdgeS003G036082P05LogY ^ 2) 2 4 = q11EdgeS003G036082P05LogH2 := by
  have hBridge1 : q11EdgeS003G036082P05LogY = N3.frac (121364737225) (2320387992777) := rfl
  have hInt2 : (2320387992777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2320387992777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5384200437023675004171729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (121364737225 : Int) * (121364737225 : Int) * (5384200437023675004171729 : Int) = (14729399441693300700625 : Int) * 2320387992777 * 2320387992777 := rfl
  have hBridge6 : (q11EdgeS003G036082P05LogY * q11EdgeS003G036082P05LogY) = N3.frac (14729399441693300700625) (5384200437023675004171729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G036082P05LogY ^ 2) = (q11EdgeS003G036082P05LogY * q11EdgeS003G036082P05LogY) := pow_two q11EdgeS003G036082P05LogY
  have hBridge8 : (q11EdgeS003G036082P05LogY ^ 2) = N3.frac (14729399441693300700625) (5384200437023675004171729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G036082P05LogH2 = N3.frac (4014049638726013964851864175439216587468412887772800814698843913892271430176) (20031023092994799835652543457169629583423729482828421105167260018721542197755) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G036082P05LogH3 = N3.frac (106521927904918429526803075547316667901615554417117) (744066768215178944551794258364851052895868619802319) := rfl
  have hInt19 : (5384200437023675004171729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (744066768215178944551794258364851052895868619802319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4006204618598959967130508691433925916684745896565684221033452003744308439551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (14729399441693300700625 : Int) * (106521927904918429526803075547316667901615554417117 : Int) * (4006204618598959967130508691433925916684745896565684221033452003744308439551 : Int) = (1569004025410799544271096801058134156733398241423318733078382029592598125 : Int) * 5384200437023675004171729 * 744066768215178944551794258364851052895868619802319 := rfl
  have hBridge23 : ((q11EdgeS003G036082P05LogY ^ 2) * q11EdgeS003G036082P05LogH3) = N3.frac (1569004025410799544271096801058134156733398241423318733078382029592598125) (4006204618598959967130508691433925916684745896565684221033452003744308439551) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4006204618598959967130508691433925916684745896565684221033452003744308439551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (20031023092994799835652543457169629583423729482828421105167260018721542197755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4006204618598959967130508691433925916684745896565684221033452003744308439551 + (1569004025410799544271096801058134156733398241423318733078382029592598125 : Int) * 5) * (20031023092994799835652543457169629583423729482828421105167260018721542197755 : Int) = (4014049638726013964851864175439216587468412887772800814698843913892271430176 : Int) * 5 * 4006204618598959967130508691433925916684745896565684221033452003744308439551 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G036082P05LogY ^ 2) * q11EdgeS003G036082P05LogH3)) = N3.frac (4014049638726013964851864175439216587468412887772800814698843913892271430176) (20031023092994799835652543457169629583423729482828421105167260018721542197755) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (20031023092994799835652543457169629583423729482828421105167260018721542197755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (20031023092994799835652543457169629583423729482828421105167260018721542197755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4014049638726013964851864175439216587468412887772800814698843913892271430176 : Int) * 20031023092994799835652543457169629583423729482828421105167260018721542197755 = (4014049638726013964851864175439216587468412887772800814698843913892271430176 : Int) * 20031023092994799835652543457169629583423729482828421105167260018721542197755 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G036082P05LogY ^ 2) * q11EdgeS003G036082P05LogH3)) = q11EdgeS003G036082P05LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G036082P05LogY ^ 2) 2 3 q11EdgeS003G036082P05LogH3 q11EdgeS003G036082P05LogH2 q11EdgeS003G036082P05LogH3_exact hBridge32
theorem q11EdgeS003G036082P05LogH1_exact : hsum (q11EdgeS003G036082P05LogY ^ 2) 1 5 = q11EdgeS003G036082P05LogH1 := by
  have hBridge1 : q11EdgeS003G036082P05LogY = N3.frac (121364737225) (2320387992777) := rfl
  have hInt2 : (2320387992777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2320387992777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5384200437023675004171729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (121364737225 : Int) * (121364737225 : Int) * (5384200437023675004171729 : Int) = (14729399441693300700625 : Int) * 2320387992777 * 2320387992777 := rfl
  have hBridge6 : (q11EdgeS003G036082P05LogY * q11EdgeS003G036082P05LogY) = N3.frac (14729399441693300700625) (5384200437023675004171729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G036082P05LogY ^ 2) = (q11EdgeS003G036082P05LogY * q11EdgeS003G036082P05LogY) := pow_two q11EdgeS003G036082P05LogY
  have hBridge8 : (q11EdgeS003G036082P05LogY ^ 2) = N3.frac (14729399441693300700625) (5384200437023675004171729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G036082P05LogH1 = N3.frac (7201894460857111193703824202094846042600261748503430662620651751167743864980876894850855947386629893) (21570208658266785493827720897015877535226722536407385471678847758445663382409590480221610027219653679) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G036082P05LogH2 = N3.frac (4014049638726013964851864175439216587468412887772800814698843913892271430176) (20031023092994799835652543457169629583423729482828421105167260018721542197755) := rfl
  have hInt19 : (5384200437023675004171729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (20031023092994799835652543457169629583423729482828421105167260018721542197755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (21570208658266785493827720897015877535226722536407385471678847758445663382409590480221610027219653679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (14729399441693300700625 : Int) * (4014049638726013964851864175439216587468412887772800814698843913892271430176 : Int) * (21570208658266785493827720897015877535226722536407385471678847758445663382409590480221610027219653679 : Int) = (11824908101516029094583903089553530858020903034302172061035831685856070844346734776985938313412000 : Int) * 5384200437023675004171729 * 20031023092994799835652543457169629583423729482828421105167260018721542197755 := rfl
  have hBridge23 : ((q11EdgeS003G036082P05LogY ^ 2) * q11EdgeS003G036082P05LogH2) = N3.frac (11824908101516029094583903089553530858020903034302172061035831685856070844346734776985938313412000) (21570208658266785493827720897015877535226722536407385471678847758445663382409590480221610027219653679) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (21570208658266785493827720897015877535226722536407385471678847758445663382409590480221610027219653679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (21570208658266785493827720897015877535226722536407385471678847758445663382409590480221610027219653679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 21570208658266785493827720897015877535226722536407385471678847758445663382409590480221610027219653679 + (11824908101516029094583903089553530858020903034302172061035831685856070844346734776985938313412000 : Int) * 3) * (21570208658266785493827720897015877535226722536407385471678847758445663382409590480221610027219653679 : Int) = (7201894460857111193703824202094846042600261748503430662620651751167743864980876894850855947386629893 : Int) * 3 * 21570208658266785493827720897015877535226722536407385471678847758445663382409590480221610027219653679 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G036082P05LogY ^ 2) * q11EdgeS003G036082P05LogH2)) = N3.frac (7201894460857111193703824202094846042600261748503430662620651751167743864980876894850855947386629893) (21570208658266785493827720897015877535226722536407385471678847758445663382409590480221610027219653679) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (21570208658266785493827720897015877535226722536407385471678847758445663382409590480221610027219653679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (21570208658266785493827720897015877535226722536407385471678847758445663382409590480221610027219653679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (7201894460857111193703824202094846042600261748503430662620651751167743864980876894850855947386629893 : Int) * 21570208658266785493827720897015877535226722536407385471678847758445663382409590480221610027219653679 = (7201894460857111193703824202094846042600261748503430662620651751167743864980876894850855947386629893 : Int) * 21570208658266785493827720897015877535226722536407385471678847758445663382409590480221610027219653679 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G036082P05LogY ^ 2) * q11EdgeS003G036082P05LogH2)) = q11EdgeS003G036082P05LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G036082P05LogY ^ 2) 1 4 q11EdgeS003G036082P05LogH2 q11EdgeS003G036082P05LogH1 q11EdgeS003G036082P05LogH2_exact hBridge32
theorem q11EdgeS003G036082P05LogH0_exact : hsum (q11EdgeS003G036082P05LogY ^ 2) 0 6 = q11EdgeS003G036082P05LogH0 := by
  have hBridge1 : q11EdgeS003G036082P05LogY = N3.frac (121364737225) (2320387992777) := rfl
  have hInt2 : (2320387992777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2320387992777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5384200437023675004171729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (121364737225 : Int) * (121364737225 : Int) * (5384200437023675004171729 : Int) = (14729399441693300700625 : Int) * 2320387992777 * 2320387992777 := rfl
  have hBridge6 : (q11EdgeS003G036082P05LogY * q11EdgeS003G036082P05LogY) = N3.frac (14729399441693300700625) (5384200437023675004171729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G036082P05LogY ^ 2) = (q11EdgeS003G036082P05LogY * q11EdgeS003G036082P05LogY) := pow_two q11EdgeS003G036082P05LogY
  have hBridge8 : (q11EdgeS003G036082P05LogY ^ 2) = N3.frac (14729399441693300700625) (5384200437023675004171729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G036082P05LogH0 = N3.frac (116244406464782767706894962291486436382460389091174932081099620759328170574826903375265746277378301459959332189548918091424116) (116138326884531884898422006798735929894723477545236035696843988055805853731387144137671548476655066335319300001093343622640991) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G036082P05LogH1 = N3.frac (7201894460857111193703824202094846042600261748503430662620651751167743864980876894850855947386629893) (21570208658266785493827720897015877535226722536407385471678847758445663382409590480221610027219653679) := rfl
  have hInt19 : (5384200437023675004171729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (21570208658266785493827720897015877535226722536407385471678847758445663382409590480221610027219653679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (116138326884531884898422006798735929894723477545236035696843988055805853731387144137671548476655066335319300001093343622640991 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (14729399441693300700625 : Int) * (7201894460857111193703824202094846042600261748503430662620651751167743864980876894850855947386629893 : Int) * (116138326884531884898422006798735929894723477545236035696843988055805853731387144137671548476655066335319300001093343622640991 : Int) = (106079580250882808472955492750506487736911545938896384255632703522316843439759237594197800723235124640032188455574468783125 : Int) * 5384200437023675004171729 * 21570208658266785493827720897015877535226722536407385471678847758445663382409590480221610027219653679 := rfl
  have hBridge23 : ((q11EdgeS003G036082P05LogY ^ 2) * q11EdgeS003G036082P05LogH1) = N3.frac (106079580250882808472955492750506487736911545938896384255632703522316843439759237594197800723235124640032188455574468783125) (116138326884531884898422006798735929894723477545236035696843988055805853731387144137671548476655066335319300001093343622640991) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (116138326884531884898422006798735929894723477545236035696843988055805853731387144137671548476655066335319300001093343622640991 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (116138326884531884898422006798735929894723477545236035696843988055805853731387144137671548476655066335319300001093343622640991 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 116138326884531884898422006798735929894723477545236035696843988055805853731387144137671548476655066335319300001093343622640991 + (106079580250882808472955492750506487736911545938896384255632703522316843439759237594197800723235124640032188455574468783125 : Int) * 1) * (116138326884531884898422006798735929894723477545236035696843988055805853731387144137671548476655066335319300001093343622640991 : Int) = (116244406464782767706894962291486436382460389091174932081099620759328170574826903375265746277378301459959332189548918091424116 : Int) * 1 * 116138326884531884898422006798735929894723477545236035696843988055805853731387144137671548476655066335319300001093343622640991 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G036082P05LogY ^ 2) * q11EdgeS003G036082P05LogH1)) = N3.frac (116244406464782767706894962291486436382460389091174932081099620759328170574826903375265746277378301459959332189548918091424116) (116138326884531884898422006798735929894723477545236035696843988055805853731387144137671548476655066335319300001093343622640991) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (116138326884531884898422006798735929894723477545236035696843988055805853731387144137671548476655066335319300001093343622640991 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (116138326884531884898422006798735929894723477545236035696843988055805853731387144137671548476655066335319300001093343622640991 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (116244406464782767706894962291486436382460389091174932081099620759328170574826903375265746277378301459959332189548918091424116 : Int) * 116138326884531884898422006798735929894723477545236035696843988055805853731387144137671548476655066335319300001093343622640991 = (116244406464782767706894962291486436382460389091174932081099620759328170574826903375265746277378301459959332189548918091424116 : Int) * 116138326884531884898422006798735929894723477545236035696843988055805853731387144137671548476655066335319300001093343622640991 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G036082P05LogY ^ 2) * q11EdgeS003G036082P05LogH1)) = q11EdgeS003G036082P05LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G036082P05LogY ^ 2) 0 5 q11EdgeS003G036082P05LogH1 q11EdgeS003G036082P05LogH0 q11EdgeS003G036082P05LogH1_exact hBridge32
theorem q11EdgeS003G036082P05LogP0_exact : (q11EdgeS003G036082P05LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G036082P05LogP0 := by
  have hBridge1 : q11EdgeS003G036082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G036082P05LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G036082P05LogP1_exact : (q11EdgeS003G036082P05LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G036082P05LogP1 := by
  have hBridge1 : q11EdgeS003G036082P05LogP1 = N3.frac (14729399441693300700625) (5384200437023675004171729) := rfl
  have hBridge2 : q11EdgeS003G036082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G036082P05LogY = N3.frac (121364737225) (2320387992777) := rfl
  have hInt4 : (2320387992777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2320387992777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5384200437023675004171729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (121364737225 : Int) * (121364737225 : Int) * (5384200437023675004171729 : Int) = (14729399441693300700625 : Int) * 2320387992777 * 2320387992777 := rfl
  have hBridge8 : (q11EdgeS003G036082P05LogY * q11EdgeS003G036082P05LogY) = N3.frac (14729399441693300700625) (5384200437023675004171729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G036082P05LogY ^ 2) = (q11EdgeS003G036082P05LogY * q11EdgeS003G036082P05LogY) := pow_two q11EdgeS003G036082P05LogY
  have hBridge10 : (q11EdgeS003G036082P05LogY ^ 2) = N3.frac (14729399441693300700625) (5384200437023675004171729) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5384200437023675004171729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5384200437023675004171729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (14729399441693300700625 : Int) * (5384200437023675004171729 : Int) = (14729399441693300700625 : Int) * 1 * 5384200437023675004171729 := rfl
  have hBridge15 : (q11EdgeS003G036082P05LogP0 * (q11EdgeS003G036082P05LogY ^ 2)) = N3.frac (14729399441693300700625) (5384200437023675004171729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5384200437023675004171729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5384200437023675004171729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (14729399441693300700625 : Int) * 5384200437023675004171729 = (14729399441693300700625 : Int) * 5384200437023675004171729 := rfl
  have hBridge19 : (q11EdgeS003G036082P05LogP0 * (q11EdgeS003G036082P05LogY ^ 2)) = q11EdgeS003G036082P05LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G036082P05LogY ^ 2) 0 q11EdgeS003G036082P05LogP0 q11EdgeS003G036082P05LogP1 q11EdgeS003G036082P05LogP0_exact hBridge19
theorem q11EdgeS003G036082P05LogP2_exact : (q11EdgeS003G036082P05LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G036082P05LogP2 := by
  have hBridge1 : q11EdgeS003G036082P05LogP2 = N3.frac (216955207912954918385942232562737115875390625) (28989614346045932904615360715513677385553322849441) := rfl
  have hBridge2 : q11EdgeS003G036082P05LogP1 = N3.frac (14729399441693300700625) (5384200437023675004171729) := rfl
  have hBridge3 : q11EdgeS003G036082P05LogY = N3.frac (121364737225) (2320387992777) := rfl
  have hInt4 : (2320387992777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2320387992777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5384200437023675004171729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (121364737225 : Int) * (121364737225 : Int) * (5384200437023675004171729 : Int) = (14729399441693300700625 : Int) * 2320387992777 * 2320387992777 := rfl
  have hBridge8 : (q11EdgeS003G036082P05LogY * q11EdgeS003G036082P05LogY) = N3.frac (14729399441693300700625) (5384200437023675004171729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G036082P05LogY ^ 2) = (q11EdgeS003G036082P05LogY * q11EdgeS003G036082P05LogY) := pow_two q11EdgeS003G036082P05LogY
  have hBridge10 : (q11EdgeS003G036082P05LogY ^ 2) = N3.frac (14729399441693300700625) (5384200437023675004171729) := hBridge9.trans hBridge8
  have hInt11 : (5384200437023675004171729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5384200437023675004171729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (28989614346045932904615360715513677385553322849441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14729399441693300700625 : Int) * (14729399441693300700625 : Int) * (28989614346045932904615360715513677385553322849441 : Int) = (216955207912954918385942232562737115875390625 : Int) * 5384200437023675004171729 * 5384200437023675004171729 := rfl
  have hBridge15 : (q11EdgeS003G036082P05LogP1 * (q11EdgeS003G036082P05LogY ^ 2)) = N3.frac (216955207912954918385942232562737115875390625) (28989614346045932904615360715513677385553322849441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (28989614346045932904615360715513677385553322849441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (28989614346045932904615360715513677385553322849441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (216955207912954918385942232562737115875390625 : Int) * 28989614346045932904615360715513677385553322849441 = (216955207912954918385942232562737115875390625 : Int) * 28989614346045932904615360715513677385553322849441 := rfl
  have hBridge19 : (q11EdgeS003G036082P05LogP1 * (q11EdgeS003G036082P05LogY ^ 2)) = q11EdgeS003G036082P05LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G036082P05LogY ^ 2) 1 q11EdgeS003G036082P05LogP1 q11EdgeS003G036082P05LogP2 q11EdgeS003G036082P05LogP1_exact hBridge19
theorem q11EdgeS003G036082P05LogP3_exact : (q11EdgeS003G036082P05LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G036082P05LogP3 := by
  have hBridge1 : q11EdgeS003G036082P05LogP3 = N3.frac (3195619918305532149182392331498885515991453229235740755508056640625) (156085894231128310407682156809113996753951138827234450170134493652375653489) := rfl
  have hBridge2 : q11EdgeS003G036082P05LogP2 = N3.frac (216955207912954918385942232562737115875390625) (28989614346045932904615360715513677385553322849441) := rfl
  have hBridge3 : q11EdgeS003G036082P05LogY = N3.frac (121364737225) (2320387992777) := rfl
  have hInt4 : (2320387992777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2320387992777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5384200437023675004171729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (121364737225 : Int) * (121364737225 : Int) * (5384200437023675004171729 : Int) = (14729399441693300700625 : Int) * 2320387992777 * 2320387992777 := rfl
  have hBridge8 : (q11EdgeS003G036082P05LogY * q11EdgeS003G036082P05LogY) = N3.frac (14729399441693300700625) (5384200437023675004171729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G036082P05LogY ^ 2) = (q11EdgeS003G036082P05LogY * q11EdgeS003G036082P05LogY) := pow_two q11EdgeS003G036082P05LogY
  have hBridge10 : (q11EdgeS003G036082P05LogY ^ 2) = N3.frac (14729399441693300700625) (5384200437023675004171729) := hBridge9.trans hBridge8
  have hInt11 : (28989614346045932904615360715513677385553322849441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5384200437023675004171729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (156085894231128310407682156809113996753951138827234450170134493652375653489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (216955207912954918385942232562737115875390625 : Int) * (14729399441693300700625 : Int) * (156085894231128310407682156809113996753951138827234450170134493652375653489 : Int) = (3195619918305532149182392331498885515991453229235740755508056640625 : Int) * 28989614346045932904615360715513677385553322849441 * 5384200437023675004171729 := rfl
  have hBridge15 : (q11EdgeS003G036082P05LogP2 * (q11EdgeS003G036082P05LogY ^ 2)) = N3.frac (3195619918305532149182392331498885515991453229235740755508056640625) (156085894231128310407682156809113996753951138827234450170134493652375653489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (156085894231128310407682156809113996753951138827234450170134493652375653489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (156085894231128310407682156809113996753951138827234450170134493652375653489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3195619918305532149182392331498885515991453229235740755508056640625 : Int) * 156085894231128310407682156809113996753951138827234450170134493652375653489 = (3195619918305532149182392331498885515991453229235740755508056640625 : Int) * 156085894231128310407682156809113996753951138827234450170134493652375653489 := rfl
  have hBridge19 : (q11EdgeS003G036082P05LogP2 * (q11EdgeS003G036082P05LogY ^ 2)) = q11EdgeS003G036082P05LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G036082P05LogY ^ 2) 2 q11EdgeS003G036082P05LogP2 q11EdgeS003G036082P05LogP3 q11EdgeS003G036082P05LogP2_exact hBridge19
theorem q11EdgeS003G036082P05LogP4_exact : (q11EdgeS003G036082P05LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G036082P05LogP4 := by
  have hBridge1 : q11EdgeS003G036082P05LogP4 = N3.frac (47069562240553496433667088916463985635709312340126103906742344952502815387402496337890625) (840397739932472162097183931052566657216625553366521511883591471108272599314659369359283507554012481) := rfl
  have hBridge2 : q11EdgeS003G036082P05LogP3 = N3.frac (3195619918305532149182392331498885515991453229235740755508056640625) (156085894231128310407682156809113996753951138827234450170134493652375653489) := rfl
  have hBridge3 : q11EdgeS003G036082P05LogY = N3.frac (121364737225) (2320387992777) := rfl
  have hInt4 : (2320387992777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2320387992777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5384200437023675004171729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (121364737225 : Int) * (121364737225 : Int) * (5384200437023675004171729 : Int) = (14729399441693300700625 : Int) * 2320387992777 * 2320387992777 := rfl
  have hBridge8 : (q11EdgeS003G036082P05LogY * q11EdgeS003G036082P05LogY) = N3.frac (14729399441693300700625) (5384200437023675004171729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G036082P05LogY ^ 2) = (q11EdgeS003G036082P05LogY * q11EdgeS003G036082P05LogY) := pow_two q11EdgeS003G036082P05LogY
  have hBridge10 : (q11EdgeS003G036082P05LogY ^ 2) = N3.frac (14729399441693300700625) (5384200437023675004171729) := hBridge9.trans hBridge8
  have hInt11 : (156085894231128310407682156809113996753951138827234450170134493652375653489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5384200437023675004171729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (840397739932472162097183931052566657216625553366521511883591471108272599314659369359283507554012481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3195619918305532149182392331498885515991453229235740755508056640625 : Int) * (14729399441693300700625 : Int) * (840397739932472162097183931052566657216625553366521511883591471108272599314659369359283507554012481 : Int) = (47069562240553496433667088916463985635709312340126103906742344952502815387402496337890625 : Int) * 156085894231128310407682156809113996753951138827234450170134493652375653489 * 5384200437023675004171729 := rfl
  have hBridge15 : (q11EdgeS003G036082P05LogP3 * (q11EdgeS003G036082P05LogY ^ 2)) = N3.frac (47069562240553496433667088916463985635709312340126103906742344952502815387402496337890625) (840397739932472162097183931052566657216625553366521511883591471108272599314659369359283507554012481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (840397739932472162097183931052566657216625553366521511883591471108272599314659369359283507554012481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (840397739932472162097183931052566657216625553366521511883591471108272599314659369359283507554012481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (47069562240553496433667088916463985635709312340126103906742344952502815387402496337890625 : Int) * 840397739932472162097183931052566657216625553366521511883591471108272599314659369359283507554012481 = (47069562240553496433667088916463985635709312340126103906742344952502815387402496337890625 : Int) * 840397739932472162097183931052566657216625553366521511883591471108272599314659369359283507554012481 := rfl
  have hBridge19 : (q11EdgeS003G036082P05LogP3 * (q11EdgeS003G036082P05LogY ^ 2)) = q11EdgeS003G036082P05LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G036082P05LogY ^ 2) 3 q11EdgeS003G036082P05LogP3 q11EdgeS003G036082P05LogP4 q11EdgeS003G036082P05LogP3_exact hBridge19
theorem q11EdgeS003G036082P05LogP5_exact : (q11EdgeS003G036082P05LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G036082P05LogP5 := by
  have hBridge1 : q11EdgeS003G036082P05LogP5 = N3.frac (693306383786756738380139296931516757303037428159965039017724998013820157935058162256701900504074192047119140625) (4524869878618125385652805459691010255638577047216988403773142391784643651872226394974216174415132454622829870172467933349649) := rfl
  have hBridge2 : q11EdgeS003G036082P05LogP4 = N3.frac (47069562240553496433667088916463985635709312340126103906742344952502815387402496337890625) (840397739932472162097183931052566657216625553366521511883591471108272599314659369359283507554012481) := rfl
  have hBridge3 : q11EdgeS003G036082P05LogY = N3.frac (121364737225) (2320387992777) := rfl
  have hInt4 : (2320387992777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2320387992777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5384200437023675004171729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (121364737225 : Int) * (121364737225 : Int) * (5384200437023675004171729 : Int) = (14729399441693300700625 : Int) * 2320387992777 * 2320387992777 := rfl
  have hBridge8 : (q11EdgeS003G036082P05LogY * q11EdgeS003G036082P05LogY) = N3.frac (14729399441693300700625) (5384200437023675004171729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G036082P05LogY ^ 2) = (q11EdgeS003G036082P05LogY * q11EdgeS003G036082P05LogY) := pow_two q11EdgeS003G036082P05LogY
  have hBridge10 : (q11EdgeS003G036082P05LogY ^ 2) = N3.frac (14729399441693300700625) (5384200437023675004171729) := hBridge9.trans hBridge8
  have hInt11 : (840397739932472162097183931052566657216625553366521511883591471108272599314659369359283507554012481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5384200437023675004171729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4524869878618125385652805459691010255638577047216988403773142391784643651872226394974216174415132454622829870172467933349649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (47069562240553496433667088916463985635709312340126103906742344952502815387402496337890625 : Int) * (14729399441693300700625 : Int) * (4524869878618125385652805459691010255638577047216988403773142391784643651872226394974216174415132454622829870172467933349649 : Int) = (693306383786756738380139296931516757303037428159965039017724998013820157935058162256701900504074192047119140625 : Int) * 840397739932472162097183931052566657216625553366521511883591471108272599314659369359283507554012481 * 5384200437023675004171729 := rfl
  have hBridge15 : (q11EdgeS003G036082P05LogP4 * (q11EdgeS003G036082P05LogY ^ 2)) = N3.frac (693306383786756738380139296931516757303037428159965039017724998013820157935058162256701900504074192047119140625) (4524869878618125385652805459691010255638577047216988403773142391784643651872226394974216174415132454622829870172467933349649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4524869878618125385652805459691010255638577047216988403773142391784643651872226394974216174415132454622829870172467933349649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4524869878618125385652805459691010255638577047216988403773142391784643651872226394974216174415132454622829870172467933349649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (693306383786756738380139296931516757303037428159965039017724998013820157935058162256701900504074192047119140625 : Int) * 4524869878618125385652805459691010255638577047216988403773142391784643651872226394974216174415132454622829870172467933349649 = (693306383786756738380139296931516757303037428159965039017724998013820157935058162256701900504074192047119140625 : Int) * 4524869878618125385652805459691010255638577047216988403773142391784643651872226394974216174415132454622829870172467933349649 := rfl
  have hBridge19 : (q11EdgeS003G036082P05LogP4 * (q11EdgeS003G036082P05LogY ^ 2)) = q11EdgeS003G036082P05LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G036082P05LogY ^ 2) 4 q11EdgeS003G036082P05LogP4 q11EdgeS003G036082P05LogP5 q11EdgeS003G036082P05LogP4_exact hBridge19
theorem q11EdgeS003G036082P05LogP6_exact : (q11EdgeS003G036082P05LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G036082P05LogP6 := by
  have hBridge1 : q11EdgeS003G036082P05LogP6 = N3.frac (10211986662271055967126550593040606342449207642423590638671123640962982947479735658375476248931044381282606993595523893833160400390625) (24362806377930973970805443698707367069602885387037440431757013301778912523109346199378543967100710096001793385099116709077243629383385419199797873121) := rfl
  have hBridge2 : q11EdgeS003G036082P05LogP5 = N3.frac (693306383786756738380139296931516757303037428159965039017724998013820157935058162256701900504074192047119140625) (4524869878618125385652805459691010255638577047216988403773142391784643651872226394974216174415132454622829870172467933349649) := rfl
  have hBridge3 : q11EdgeS003G036082P05LogY = N3.frac (121364737225) (2320387992777) := rfl
  have hInt4 : (2320387992777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2320387992777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5384200437023675004171729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (121364737225 : Int) * (121364737225 : Int) * (5384200437023675004171729 : Int) = (14729399441693300700625 : Int) * 2320387992777 * 2320387992777 := rfl
  have hBridge8 : (q11EdgeS003G036082P05LogY * q11EdgeS003G036082P05LogY) = N3.frac (14729399441693300700625) (5384200437023675004171729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G036082P05LogY ^ 2) = (q11EdgeS003G036082P05LogY * q11EdgeS003G036082P05LogY) := pow_two q11EdgeS003G036082P05LogY
  have hBridge10 : (q11EdgeS003G036082P05LogY ^ 2) = N3.frac (14729399441693300700625) (5384200437023675004171729) := hBridge9.trans hBridge8
  have hInt11 : (4524869878618125385652805459691010255638577047216988403773142391784643651872226394974216174415132454622829870172467933349649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5384200437023675004171729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (24362806377930973970805443698707367069602885387037440431757013301778912523109346199378543967100710096001793385099116709077243629383385419199797873121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (693306383786756738380139296931516757303037428159965039017724998013820157935058162256701900504074192047119140625 : Int) * (14729399441693300700625 : Int) * (24362806377930973970805443698707367069602885387037440431757013301778912523109346199378543967100710096001793385099116709077243629383385419199797873121 : Int) = (10211986662271055967126550593040606342449207642423590638671123640962982947479735658375476248931044381282606993595523893833160400390625 : Int) * 4524869878618125385652805459691010255638577047216988403773142391784643651872226394974216174415132454622829870172467933349649 * 5384200437023675004171729 := rfl
  have hBridge15 : (q11EdgeS003G036082P05LogP5 * (q11EdgeS003G036082P05LogY ^ 2)) = N3.frac (10211986662271055967126550593040606342449207642423590638671123640962982947479735658375476248931044381282606993595523893833160400390625) (24362806377930973970805443698707367069602885387037440431757013301778912523109346199378543967100710096001793385099116709077243629383385419199797873121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (24362806377930973970805443698707367069602885387037440431757013301778912523109346199378543967100710096001793385099116709077243629383385419199797873121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (24362806377930973970805443698707367069602885387037440431757013301778912523109346199378543967100710096001793385099116709077243629383385419199797873121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (10211986662271055967126550593040606342449207642423590638671123640962982947479735658375476248931044381282606993595523893833160400390625 : Int) * 24362806377930973970805443698707367069602885387037440431757013301778912523109346199378543967100710096001793385099116709077243629383385419199797873121 = (10211986662271055967126550593040606342449207642423590638671123640962982947479735658375476248931044381282606993595523893833160400390625 : Int) * 24362806377930973970805443698707367069602885387037440431757013301778912523109346199378543967100710096001793385099116709077243629383385419199797873121 := rfl
  have hBridge19 : (q11EdgeS003G036082P05LogP5 * (q11EdgeS003G036082P05LogY ^ 2)) = q11EdgeS003G036082P05LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G036082P05LogY ^ 2) 5 q11EdgeS003G036082P05LogP5 q11EdgeS003G036082P05LogP6 q11EdgeS003G036082P05LogP5_exact hBridge19
def q11EdgeS003G036082P05LogPositive : QI := ⟨((877245359837 : Rat) / 1099511627776), ((877245359839 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G036082P05LogPositive_exact : logPos q11EdgeS003G036082P05LogArgument q11EdgeS003G036082P05LogK = q11EdgeS003G036082P05LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G036082P05LogArgument q11EdgeS003G036082P05LogK q11EdgeS003G036082P05LogDown q11EdgeS003G036082P05LogUp q11EdgeS003G036082P05LogY q11EdgeS003G036082P05LogH0 q11EdgeS003G036082P05LogP6 q11EdgeS003G036082P05LogPositive
    q11EdgeS003G036082P05LogDown_exact q11EdgeS003G036082P05LogUp_exact q11EdgeS003G036082P05LogY_exact q11EdgeS003G036082P05LogH0_exact q11EdgeS003G036082P05LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G036082P05LogDown = N3.frac (1220876365001) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G036082P05LogUp = N3.frac (610438182501) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G036082P05LogY = N3.frac (121364737225) (2320387992777) := rfl
  have hBridge7 : q11EdgeS003G036082P05LogH0 = N3.frac (116244406464782767706894962291486436382460389091174932081099620759328170574826903375265746277378301459959332189548918091424116) (116138326884531884898422006798735929894723477545236035696843988055805853731387144137671548476655066335319300001093343622640991) := rfl
  have hBridge8 : q11EdgeS003G036082P05LogP6 = N3.frac (10211986662271055967126550593040606342449207642423590638671123640962982947479735658375476248931044381282606993595523893833160400390625) (24362806377930973970805443698707367069602885387037440431757013301778912523109346199378543967100710096001793385099116709077243629383385419199797873121) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1220876365001 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1220876365000 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G036082P05LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2320387992777 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2320387992776 rfl
  have hInt15 : (0 : Int) * 2320387992777 ≤ (121364737225 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 121364737225 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS003G036082P05LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2320387992777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (116138326884531884898422006798735929894723477545236035696843988055805853731387144137671548476655066335319300001093343622640991 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (269485979204078036248705838890403111789287998984647476089288541918531107600980271109514066920247101416799335750925677513955462838172122007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (121364737225 : Int) * (116244406464782767706894962291486436382460389091174932081099620759328170574826903375265746277378301459959332189548918091424116 : Int) * (269485979204078036248705838890403111789287998984647476089288541918531107600980271109514066920247101416799335750925677513955462838172122007 : Int) = (14107971844474451819455522919182535206208984721021702198529877862503018389353844327999592861497539518604798210371088335448736364367918100 : Int) * 2320387992777 * 116138326884531884898422006798735929894723477545236035696843988055805853731387144137671548476655066335319300001093343622640991 := rfl
  have hBridge21 : (q11EdgeS003G036082P05LogY * q11EdgeS003G036082P05LogH0) = N3.frac (14107971844474451819455522919182535206208984721021702198529877862503018389353844327999592861497539518604798210371088335448736364367918100) (269485979204078036248705838890403111789287998984647476089288541918531107600980271109514066920247101416799335750925677513955462838172122007) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (269485979204078036248705838890403111789287998984647476089288541918531107600980271109514066920247101416799335750925677513955462838172122007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (269485979204078036248705838890403111789287998984647476089288541918531107600980271109514066920247101416799335750925677513955462838172122007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (14107971844474451819455522919182535206208984721021702198529877862503018389353844327999592861497539518604798210371088335448736364367918100 : Int) * (269485979204078036248705838890403111789287998984647476089288541918531107600980271109514066920247101416799335750925677513955462838172122007 : Int) = (28215943688948903638911045838365070412417969442043404397059755725006036778707688655999185722995079037209596420742176670897472728735836200 : Int) * 1 * 269485979204078036248705838890403111789287998984647476089288541918531107600980271109514066920247101416799335750925677513955462838172122007 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS003G036082P05LogY * q11EdgeS003G036082P05LogH0)) = N3.frac (28215943688948903638911045838365070412417969442043404397059755725006036778707688655999185722995079037209596420742176670897472728735836200) (269485979204078036248705838890403111789287998984647476089288541918531107600980271109514066920247101416799335750925677513955462838172122007) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2320387992777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (24362806377930973970805443698707367069602885387037440431757013301778912523109346199378543967100710096001793385099116709077243629383385419199797873121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (56531163389701946362373876902028470224138387673715391177992360342707260192923564454464773280621659423872980325842415601771407201032724191049987704335350910447017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (121364737225 : Int) * (10211986662271055967126550593040606342449207642423590638671123640962982947479735658375476248931044381282606993595523893833160400390625 : Int) * (56531163389701946362373876902028470224138387673715391177992360342707260192923564454464773280621659423872980325842415601771407201032724191049987704335350910447017 : Int) = (1239375077811731529173582051045041102506016448432200840003290843880957671373034094191202045335744888479176306240668015311270309984683990478515625 : Int) * 2320387992777 * 24362806377930973970805443698707367069602885387037440431757013301778912523109346199378543967100710096001793385099116709077243629383385419199797873121 := rfl
  have hBridge31 : (q11EdgeS003G036082P05LogY * q11EdgeS003G036082P05LogP6) = N3.frac (1239375077811731529173582051045041102506016448432200840003290843880957671373034094191202045335744888479176306240668015311270309984683990478515625) (56531163389701946362373876902028470224138387673715391177992360342707260192923564454464773280621659423872980325842415601771407201032724191049987704335350910447017) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2320387992777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2320387992777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5384200437023675004171729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (121364737225 : Int) * (121364737225 : Int) * (5384200437023675004171729 : Int) = (14729399441693300700625 : Int) * 2320387992777 * 2320387992777 := rfl
  have hBridge36 : (q11EdgeS003G036082P05LogY * q11EdgeS003G036082P05LogY) = N3.frac (14729399441693300700625) (5384200437023675004171729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS003G036082P05LogY ^ 2) = (q11EdgeS003G036082P05LogY * q11EdgeS003G036082P05LogY) := pow_two q11EdgeS003G036082P05LogY
  have hBridge38 : (q11EdgeS003G036082P05LogY ^ 2) = N3.frac (14729399441693300700625) (5384200437023675004171729) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5384200437023675004171729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5384200437023675004171729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5384200437023675004171729 - (14729399441693300700625 : Int) * 1) * (5384200437023675004171729 : Int) = (5369471037581981703471104 : Int) * 1 * 5384200437023675004171729 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS003G036082P05LogY ^ 2)) = N3.frac (5369471037581981703471104) (5384200437023675004171729) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (56531163389701946362373876902028470224138387673715391177992360342707260192923564454464773280621659423872980325842415601771407201032724191049987704335350910447017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5384200437023675004171729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (56376512741716255993403765200624023150375814530389754736344662112867759198962179053624391910544759964292867018228289040762533697912976261519373140130073141051392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5369471037581981703471104 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (1239375077811731529173582051045041102506016448432200840003290843880957671373034094191202045335744888479176306240668015311270309984683990478515625 : Int) * 5384200437023675004171729 * (56376512741716255993403765200624023150375814530389754736344662112867759198962179053624391910544759964292867018228289040762533697912976261519373140130073141051392 : Int) = (1239375077811731529173582051045041102506016448432200840003290843880957671373034094191202045335744888479176306240668015311270309984683990478515625 : Int) * 56531163389701946362373876902028470224138387673715391177992360342707260192923564454464773280621659423872980325842415601771407201032724191049987704335350910447017 * (5369471037581981703471104 : Int) := rfl
  have hBridge49 : ((q11EdgeS003G036082P05LogY * q11EdgeS003G036082P05LogP6) / ((1 : Rat) - (q11EdgeS003G036082P05LogY ^ 2))) = N3.frac (1239375077811731529173582051045041102506016448432200840003290843880957671373034094191202045335744888479176306240668015311270309984683990478515625) (56376512741716255993403765200624023150375814530389754736344662112867759198962179053624391910544759964292867018228289040762533697912976261519373140130073141051392) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (56376512741716255993403765200624023150375814530389754736344662112867759198962179053624391910544759964292867018228289040762533697912976261519373140130073141051392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (28188256370858127996701882600312011575187907265194877368172331056433879599481089526812195955272379982146433509114144520381266848956488130759686570065036570525696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (1239375077811731529173582051045041102506016448432200840003290843880957671373034094191202045335744888479176306240668015311270309984683990478515625 : Int) * (28188256370858127996701882600312011575187907265194877368172331056433879599481089526812195955272379982146433509114144520381266848956488130759686570065036570525696 : Int) = (1239375077811731529173582051045041102506016448432200840003290843880957671373034094191202045335744888479176306240668015311270309984683990478515625 : Int) * 1 * 56376512741716255993403765200624023150375814530389754736344662112867759198962179053624391910544759964292867018228289040762533697912976261519373140130073141051392 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS003G036082P05LogY * q11EdgeS003G036082P05LogP6) / ((1 : Rat) - (q11EdgeS003G036082P05LogY ^ 2)))) = N3.frac (1239375077811731529173582051045041102506016448432200840003290843880957671373034094191202045335744888479176306240668015311270309984683990478515625) (28188256370858127996701882600312011575187907265194877368172331056433879599481089526812195955272379982146433509114144520381266848956488130759686570065036570525696) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge60 : (q11EdgeS003G036082P05LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS003G036082P05LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge61 : (q11EdgeS003G036082P05LogK : Rat) = N3.frac (1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS003G036082P05LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((610438182501 : Int) * 1099511627776 - (1220876365001 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS003G036082P05LogUp - q11EdgeS003G036082P05LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1220876365001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1220876365001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1220876365001 : Int) = (1 : Int) * 1099511627776 * (1220876365001 : Int) := rfl
  have hBridge76 : ((q11EdgeS003G036082P05LogUp - q11EdgeS003G036082P05LogDown) / q11EdgeS003G036082P05LogDown) = N3.frac (1) (1220876365001) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (269485979204078036248705838890403111789287998984647476089288541918531107600980271109514066920247101416799335750925677513955462838172122007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (28188256370858127996701882600312011575187907265194877368172331056433879599481089526812195955272379982146433509114144520381266848956488130759686570065036570525696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (2170495740556075855746044960224024891289468859420005557349269491345408729160043893564539088555973258625275380201789128069357547369649586068495865895007815930478592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((28215943688948903638911045838365070412417969442043404397059755725006036778707688655999185722995079037209596420742176670897472728735836200 : Int) * 28188256370858127996701882600312011575187907265194877368172331056433879599481089526812195955272379982146433509114144520381266848956488130759686570065036570525696 - (1239375077811731529173582051045041102506016448432200840003290843880957671373034094191202045335744888479176306240668015311270309984683990478515625 : Int) * 269485979204078036248705838890403111789287998984647476089288541918531107600980271109514066920247101416799335750925677513955462838172122007) * (2170495740556075855746044960224024891289468859420005557349269491345408729160043893564539088555973258625275380201789128069357547369649586068495865895007815930478592 : Int) = (227257038653782761620883002502485594885740441247396362549950883256522007668759768153900198429896461298593373191405635132953749711309122355148673251137857120044075 : Int) * 269485979204078036248705838890403111789287998984647476089288541918531107600980271109514066920247101416799335750925677513955462838172122007 * 28188256370858127996701882600312011575187907265194877368172331056433879599481089526812195955272379982146433509114144520381266848956488130759686570065036570525696 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS003G036082P05LogY * q11EdgeS003G036082P05LogH0)) - ((2 : Rat) * ((q11EdgeS003G036082P05LogY * q11EdgeS003G036082P05LogP6) / ((1 : Rat) - (q11EdgeS003G036082P05LogY ^ 2))))) = N3.frac (227257038653782761620883002502485594885740441247396362549950883256522007668759768153900198429896461298593373191405635132953749711309122355148673251137857120044075) (2170495740556075855746044960224024891289468859420005557349269491345408729160043893564539088555973258625275380201789128069357547369649586068495865895007815930478592) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS003G036082P05LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (2170495740556075855746044960224024891289468859420005557349269491345408729160043893564539088555973258625275380201789128069357547369649586068495865895007815930478592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1034973020818746497986814956771862455029234342298510340380320306465820660190603205473203224447237614929807367421049655947378896412682335886238034198287876096000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((227257038653782761620883002502485594885740441247396362549950883256522007668759768153900198429896461298593373191405635132953749711309122355148673251137857120044075 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 2170495740556075855746044960224024891289468859420005557349269491345408729160043893564539088555973258625275380201789128069357547369649586068495865895007815930478592) * (1034973020818746497986814956771862455029234342298510340380320306465820660190603205473203224447237614929807367421049655947378896412682335886238034198287876096000000000000000000000 : Int) = (825753231829451218572279602775584611491907796975317515760634609800540312721133735716931411818283487639703411925416558758168653152504540550707121602969451424875200377462280730407 : Int) * 2170495740556075855746044960224024891289468859420005557349269491345408729160043893564539088555973258625275380201789128069357547369649586068495865895007815930478592 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS003G036082P05LogY * q11EdgeS003G036082P05LogH0)) - ((2 : Rat) * ((q11EdgeS003G036082P05LogY * q11EdgeS003G036082P05LogP6) / ((1 : Rat) - (q11EdgeS003G036082P05LogY ^ 2))))) + ((q11EdgeS003G036082P05LogK : Rat) * L2.lo)) = N3.frac (825753231829451218572279602775584611491907796975317515760634609800540312721133735716931411818283487639703411925416558758168653152504540550707121602969451424875200377462280730407) (1034973020818746497986814956771862455029234342298510340380320306465820660190603205473203224447237614929807367421049655947378896412682335886238034198287876096000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (269485979204078036248705838890403111789287998984647476089288541918531107600980271109514066920247101416799335750925677513955462838172122007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (28188256370858127996701882600312011575187907265194877368172331056433879599481089526812195955272379982146433509114144520381266848956488130759686570065036570525696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2170495740556075855746044960224024891289468859420005557349269491345408729160043893564539088555973258625275380201789128069357547369649586068495865895007815930478592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((28215943688948903638911045838365070412417969442043404397059755725006036778707688655999185722995079037209596420742176670897472728735836200 : Int) * 28188256370858127996701882600312011575187907265194877368172331056433879599481089526812195955272379982146433509114144520381266848956488130759686570065036570525696 + (1239375077811731529173582051045041102506016448432200840003290843880957671373034094191202045335744888479176306240668015311270309984683990478515625 : Int) * 269485979204078036248705838890403111789287998984647476089288541918531107600980271109514066920247101416799335750925677513955462838172122007) * (2170495740556075855746044960224024891289468859420005557349269491345408729160043893564539088555973258625275380201789128069357547369649586068495865895007815930478592 : Int) = (227257038653782952484644985509141087617376302183726148476483941815451368175549725821381589877146966743708354896118460926104910774183480290776410892472390811450325 : Int) * 269485979204078036248705838890403111789287998984647476089288541918531107600980271109514066920247101416799335750925677513955462838172122007 * 28188256370858127996701882600312011575187907265194877368172331056433879599481089526812195955272379982146433509114144520381266848956488130759686570065036570525696 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS003G036082P05LogY * q11EdgeS003G036082P05LogH0)) + ((2 : Rat) * ((q11EdgeS003G036082P05LogY * q11EdgeS003G036082P05LogP6) / ((1 : Rat) - (q11EdgeS003G036082P05LogY ^ 2))))) = N3.frac (227257038653782952484644985509141087617376302183726148476483941815451368175549725821381589877146966743708354896118460926104910774183480290776410892472390811450325) (2170495740556075855746044960224024891289468859420005557349269491345408729160043893564539088555973258625275380201789128069357547369649586068495865895007815930478592) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (2170495740556075855746044960224024891289468859420005557349269491345408729160043893564539088555973258625275380201789128069357547369649586068495865895007815930478592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1220876365001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (2170495740556075855746044960224024891289468859420005557349269491345408729160043893564539088555973258625275380201789128069357547369649586068495865895007815930478592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((227257038653782952484644985509141087617376302183726148476483941815451368175549725821381589877146966743708354896118460926104910774183480290776410892472390811450325 : Int) * 1220876365001 + (1 : Int) * 2170495740556075855746044960224024891289468859420005557349269491345408729160043893564539088555973258625275380201789128069357547369649586068495865895007815930478592) * (2170495740556075855746044960224024891289468859420005557349269491345408729160043893564539088555973258625275380201789128069357547369649586068495865895007815930478592 : Int) = (227257038655560770290589896268339952155526998570375682938585971305462150276205264309965066022232268327387459010024045687005645832076469162185807532890674663848917 : Int) * 2170495740556075855746044960224024891289468859420005557349269491345408729160043893564539088555973258625275380201789128069357547369649586068495865895007815930478592 * 1220876365001 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS003G036082P05LogY * q11EdgeS003G036082P05LogH0)) + ((2 : Rat) * ((q11EdgeS003G036082P05LogY * q11EdgeS003G036082P05LogP6) / ((1 : Rat) - (q11EdgeS003G036082P05LogY ^ 2))))) + ((q11EdgeS003G036082P05LogUp - q11EdgeS003G036082P05LogDown) / q11EdgeS003G036082P05LogDown)) = N3.frac (227257038655560770290589896268339952155526998570375682938585971305462150276205264309965066022232268327387459010024045687005645832076469162185807532890674663848917) (2170495740556075855746044960224024891289468859420005557349269491345408729160043893564539088555973258625275380201789128069357547369649586068495865895007815930478592) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS003G036082P05LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (2170495740556075855746044960224024891289468859420005557349269491345408729160043893564539088555973258625275380201789128069357547369649586068495865895007815930478592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1034973020818746497986814956771862455029234342298510340380320306465820660190603205473203224447237614929807367421049655947378896412682335886238034198287876096000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((227257038655560770290589896268339952155526998570375682938585971305462150276205264309965066022232268327387459010024045687005645832076469162185807532890674663848917 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 2170495740556075855746044960224024891289468859420005557349269491345408729160043893564539088555973258625275380201789128069357547369649586068495865895007815930478592) * (1034973020818746497986814956771862455029234342298510340380320306465820660190603205473203224447237614929807367421049655947378896412682335886238034198287876096000000000000000000000 : Int) = (825753231830299039174638129723755479948525439513008319898782229481116707834504042517492494811550475880116422001545701430076636694455308036853329330936936437822920841164963137753 : Int) * 2170495740556075855746044960224024891289468859420005557349269491345408729160043893564539088555973258625275380201789128069357547369649586068495865895007815930478592 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS003G036082P05LogY * q11EdgeS003G036082P05LogH0)) + ((2 : Rat) * ((q11EdgeS003G036082P05LogY * q11EdgeS003G036082P05LogP6) / ((1 : Rat) - (q11EdgeS003G036082P05LogY ^ 2))))) + ((q11EdgeS003G036082P05LogUp - q11EdgeS003G036082P05LogDown) / q11EdgeS003G036082P05LogDown)) + ((q11EdgeS003G036082P05LogK : Rat) * L2.hi)) = N3.frac (825753231830299039174638129723755479948525439513008319898782229481116707834504042517492494811550475880116422001545701430076636694455308036853329330936936437822920841164963137753) (1034973020818746497986814956771862455029234342298510340380320306465820660190603205473203224447237614929807367421049655947378896412682335886238034198287876096000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (1034973020818746497986814956771862455029234342298510340380320306465820660190603205473203224447237614929807367421049655947378896412682335886238034198287876096000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (877245359837 : Int) * 1034973020818746497986814956771862455029234342298510340380320306465820660190603205473203224447237614929807367421049655947378896412682335886238034198287876096000000000000000000000 ≤ (825753231829451218572279602775584611491907796975317515760634609800540312721133735716931411818283487639703411925416558758168653152504540550707121602969451424875200377462280730407 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 364439767466825923919644532693186739782757832420455925627719133907223722885236480821044483212167121603434707254917843924357157242404135003956256216303388325721909931278788984832 rfl
  have hInt114 : (825753231829451218572279602775584611491907796975317515760634609800540312721133735716931411818283487639703411925416558758168653152504540550707121602969451424875200377462280730407 : Int) * 1099511627776 < ((877245359837 : Int)+1) * 1034973020818746497986814956771862455029234342298510340380320306465820660190603205473203224447237614929807367421049655947378896412682335886238034198287876096000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 670533253351920574067170424078675715246476509878054414752601172558596937305366724652158741235070493326372660166131812023021739170278200882281777981984487770278090068721211015167 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS003G036082P05LogY * q11EdgeS003G036082P05LogH0)) - ((2 : Rat) * ((q11EdgeS003G036082P05LogY * q11EdgeS003G036082P05LogP6) / ((1 : Rat) - (q11EdgeS003G036082P05LogY ^ 2))))) + ((q11EdgeS003G036082P05LogK : Rat) * L2.lo))) = N3.frac (877245359837) 1099511627776 := root129_rdn_cert (877245359837 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (1034973020818746497986814956771862455029234342298510340380320306465820660190603205473203224447237614929807367421049655947378896412682335886238034198287876096000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((877245359839 : Int)-1) * 1034973020818746497986814956771862455029234342298510340380320306465820660190603205473203224447237614929807367421049655947378896412682335886238034198287876096000000000000000000000 < (825753231830299039174638129723755479948525439513008319898782229481116707834504042517492494811550475880116422001545701430076636694455308036853329330936936437822920841164963137753 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 261655357209332215469742738440561270609638980243031677617724188465321154444072227392257947146488242006270680214757079877084601974834187224678268605048075264083767729837549027327 rfl
  have hInt118 : (825753231830299039174638129723755479948525439513008319898782229481116707834504042517492494811550475880116422001545701430076636694455308036853329330936936437822920841164963137753 : Int) * 1099511627776 ≤ (877245359839 : Int) * 1034973020818746497986814956771862455029234342298510340380320306465820660190603205473203224447237614929807367421049655947378896412682335886238034198287876096000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 773317663609414282517072218331301184419595362055478662762596118000499505746530978080945277300749372923536687206292576070294294437848148661559765593239800831916232270162450972672 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS003G036082P05LogY * q11EdgeS003G036082P05LogH0)) + ((2 : Rat) * ((q11EdgeS003G036082P05LogY * q11EdgeS003G036082P05LogP6) / ((1 : Rat) - (q11EdgeS003G036082P05LogY ^ 2))))) + ((q11EdgeS003G036082P05LogUp - q11EdgeS003G036082P05LogDown) / q11EdgeS003G036082P05LogDown)) + ((q11EdgeS003G036082P05LogK : Rat) * L2.hi))) = N3.frac (877245359839) 1099511627776 := root129_rup_cert (877245359839 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS003G036082P05LogPositive.lo = N3.frac (877245359837) (1099511627776) := rfl
  have hBridge121 : q11EdgeS003G036082P05LogPositive.hi = N3.frac (877245359839) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (877245359837 : Int) * 1099511627776 = (877245359837 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS003G036082P05LogY * q11EdgeS003G036082P05LogH0)) - ((2 : Rat) * ((q11EdgeS003G036082P05LogY * q11EdgeS003G036082P05LogP6) / ((1 : Rat) - (q11EdgeS003G036082P05LogY ^ 2))))) + ((q11EdgeS003G036082P05LogK : Rat) * L2.lo))) = q11EdgeS003G036082P05LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (877245359839 : Int) * 1099511627776 = (877245359839 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS003G036082P05LogY * q11EdgeS003G036082P05LogH0)) + ((2 : Rat) * ((q11EdgeS003G036082P05LogY * q11EdgeS003G036082P05LogP6) / ((1 : Rat) - (q11EdgeS003G036082P05LogY ^ 2))))) + ((q11EdgeS003G036082P05LogUp - q11EdgeS003G036082P05LogDown) / q11EdgeS003G036082P05LogDown)) + ((q11EdgeS003G036082P05LogK : Rat) * L2.hi))) = q11EdgeS003G036082P05LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS003G036082P05LogValue : QI := ⟨((877245359837 : Rat) / 1099511627776), ((877245359839 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G036082P05LogValue_exact : logI q11EdgeS003G036082P05LogArgument = q11EdgeS003G036082P05LogValue := by
  refine q11LogI082_exact q11EdgeS003G036082P05LogArgument q11EdgeS003G036082P05LogK q11EdgeS003G036082P05LogPositive q11EdgeS003G036082P05LogValue q11EdgeS003G036082P05LogK_exact q11EdgeS003G036082P05LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G036082P05LogArgument = N3.frac (3749370039686549392215461097549070501769) (1688326547080614763438832255820006250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1688326547080614763438832255820006250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1688326547080614763438832255820006249999 rfl
  have hInt7 : (0 : Int) * 1688326547080614763438832255820006250000 < (3749370039686549392215461097549070501769 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3749370039686549392215461097549070501768 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G036082P05LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G036082P05LogPositive.lo = N3.frac (877245359837) (1099511627776) := rfl
  have hBridge10 : q11EdgeS003G036082P05LogPositive.hi = N3.frac (877245359839) (1099511627776) := rfl
  have hBridge11 : q11EdgeS003G036082P05LogValue.lo = N3.frac (877245359837) (1099511627776) := rfl
  have hBridge12 : q11EdgeS003G036082P05LogValue.hi = N3.frac (877245359839) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (877245359837 : Int) * 1099511627776 = (877245359837 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS003G036082P05LogPositive.lo = q11EdgeS003G036082P05LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (877245359839 : Int) * 1099511627776 = (877245359839 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS003G036082P05LogPositive.hi = q11EdgeS003G036082P05LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G036082P05AtanMagnitude : Rat := ((57742487383038504637 : Rat) / 20375848215625000000)
def q11EdgeS003G036082P05AtanReduced : Rat := ((20375848215625000000 : Rat) / 57742487383038504637)
def q11EdgeS003G036082P05AtanRatio : Rat := ((23760905479461495363 : Rat) / 251345797747779018548)
def q11EdgeS003G036082P05AtanDown : Rat := ((103942027657 : Rat) / 1099511627776)
def q11EdgeS003G036082P05AtanUp : Rat := ((51971013829 : Rat) / 549755813888)
def q11EdgeS003G036082P05AtanIndex : Nat := 1
theorem q11EdgeS003G036082P05AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G036082P05AtanArgument = q11EdgeS003G036082P05AtanMagnitude := by
  have hBridge1 : q11EdgeS003G036082P05AtanArgument = N3.frac (57742487383038504637) (20375848215625000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (20375848215625000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20375848215624999999 rfl
  have hInt5 : (0 : Int) * 20375848215625000000 ≤ (57742487383038504637 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 57742487383038504637 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G036082P05AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G036082P05AtanMagnitude = N3.frac (57742487383038504637) (20375848215625000000) := rfl
  have hInt8 : (20375848215625000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (20375848215625000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (57742487383038504637 : Int) * 20375848215625000000 = (57742487383038504637 : Int) * 20375848215625000000 := rfl
  have hBridge11 : q11EdgeS003G036082P05AtanArgument = q11EdgeS003G036082P05AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G036082P05AtanReduced_exact : q11AtanPArg082 q11EdgeS003G036082P05AtanMagnitude = q11EdgeS003G036082P05AtanReduced := by
  have hBridge1 : q11EdgeS003G036082P05AtanMagnitude = N3.frac (57742487383038504637) (20375848215625000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (20375848215625000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20375848215624999999 rfl
  have hInt5 : (1 : Int) * 20375848215625000000 < (57742487383038504637 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 37366639167413504636 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G036082P05AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (20375848215625000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (57742487383038504637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (57742487383038504637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 20375848215625000000 * (57742487383038504637 : Int) = (20375848215625000000 : Int) * 1 * (57742487383038504637 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G036082P05AtanMagnitude) = N3.frac (20375848215625000000) (57742487383038504637) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G036082P05AtanReduced = N3.frac (20375848215625000000) (57742487383038504637) := rfl
  have hInt14 : (57742487383038504637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (57742487383038504637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (20375848215625000000 : Int) * 57742487383038504637 = (20375848215625000000 : Int) * 57742487383038504637 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G036082P05AtanMagnitude) = q11EdgeS003G036082P05AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G036082P05AtanIndex_exact : atIdx q11EdgeS003G036082P05AtanReduced = q11EdgeS003G036082P05AtanIndex := by
  have hBridge1 : q11EdgeS003G036082P05AtanReduced = N3.frac (20375848215625000000) (57742487383038504637) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (57742487383038504637 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 57742487383038504636 rfl
  have hInt12 : (1 : Int) * 57742487383038504637 ≤ (20375848215625000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 105264298341961495363 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G036082P05AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (57742487383038504637 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 57742487383038504636 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (20375848215625000000 : Int) * 8 < (3 : Int) * 57742487383038504637 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10220676424115513910 rfl
  have hBridge25 : q11EdgeS003G036082P05AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G036082P05AtanIndex]
theorem q11EdgeS003G036082P05AtanRatio_exact : (q11EdgeS003G036082P05AtanReduced - (q11EdgeS003G036082P05AtanIndex : Rat) / 4) / (1 + q11EdgeS003G036082P05AtanReduced * ((q11EdgeS003G036082P05AtanIndex : Rat) / 4)) = q11EdgeS003G036082P05AtanRatio := by
  have hBridge1 : q11EdgeS003G036082P05AtanReduced = N3.frac (20375848215625000000) (57742487383038504637) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G036082P05AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G036082P05AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G036082P05AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G036082P05AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (57742487383038504637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (230969949532154018548 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((20375848215625000000 : Int) * 4 - (1 : Int) * 57742487383038504637) * (230969949532154018548 : Int) = (23760905479461495363 : Int) * 57742487383038504637 * 4 := rfl
  have hBridge16 : (q11EdgeS003G036082P05AtanReduced - ((q11EdgeS003G036082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (23760905479461495363) (230969949532154018548) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (57742487383038504637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (57742487383038504637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (20375848215625000000 : Int) * (1 : Int) * (57742487383038504637 : Int) = (5093962053906250000 : Int) * 57742487383038504637 * 4 := rfl
  have hBridge22 : (q11EdgeS003G036082P05AtanReduced * ((q11EdgeS003G036082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (5093962053906250000) (57742487383038504637) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (57742487383038504637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (57742487383038504637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 57742487383038504637 + (5093962053906250000 : Int) * 1) * (57742487383038504637 : Int) = (62836449436944754637 : Int) * 1 * 57742487383038504637 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G036082P05AtanReduced * ((q11EdgeS003G036082P05AtanIndex : Rat) / (4 : Rat)))) = N3.frac (62836449436944754637) (57742487383038504637) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (230969949532154018548 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (57742487383038504637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (251345797747779018548 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (62836449436944754637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (23760905479461495363 : Int) * 57742487383038504637 * (251345797747779018548 : Int) = (23760905479461495363 : Int) * 230969949532154018548 * (62836449436944754637 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G036082P05AtanReduced - ((q11EdgeS003G036082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G036082P05AtanReduced * ((q11EdgeS003G036082P05AtanIndex : Rat) / (4 : Rat))))) = N3.frac (23760905479461495363) (251345797747779018548) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G036082P05AtanRatio = N3.frac (23760905479461495363) (251345797747779018548) := rfl
  have hInt35 : (251345797747779018548 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (251345797747779018548 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (23760905479461495363 : Int) * 251345797747779018548 = (23760905479461495363 : Int) * 251345797747779018548 := rfl
  have hBridge38 : ((q11EdgeS003G036082P05AtanReduced - ((q11EdgeS003G036082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G036082P05AtanReduced * ((q11EdgeS003G036082P05AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G036082P05AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G036082P05AtanDown_exact : rdn q11EdgeS003G036082P05AtanRatio = q11EdgeS003G036082P05AtanDown := by
  have hBridge1 : q11EdgeS003G036082P05AtanRatio = N3.frac (23760905479461495363) (251345797747779018548) := rfl
  have hInt2 : 0 < (251345797747779018548 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (103942027657 : Int) * 251345797747779018548 ≤ (23760905479461495363 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 184011446246674020652 rfl
  have hInt4 : (23760905479461495363 : Int) * 1099511627776 < ((103942027657 : Int)+1) * 251345797747779018548 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 67334351501104997895 rfl
  have hBridge5 : (rdn q11EdgeS003G036082P05AtanRatio) = N3.frac (103942027657) 1099511627776 := root129_rdn_cert (103942027657 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G036082P05AtanDown = N3.frac (103942027657) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (103942027657 : Int) * 1099511627776 = (103942027657 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G036082P05AtanRatio) = q11EdgeS003G036082P05AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G036082P05AtanUp_exact : rup q11EdgeS003G036082P05AtanRatio = q11EdgeS003G036082P05AtanUp := by
  have hBridge1 : q11EdgeS003G036082P05AtanRatio = N3.frac (23760905479461495363) (251345797747779018548) := rfl
  have hInt2 : 0 < (251345797747779018548 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((103942027658 : Int)-1) * 251345797747779018548 < (23760905479461495363 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 184011446246674020651 rfl
  have hInt4 : (23760905479461495363 : Int) * 1099511627776 ≤ (103942027658 : Int) * 251345797747779018548 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 67334351501104997896 rfl
  have hBridge5 : (rup q11EdgeS003G036082P05AtanRatio) = N3.frac (103942027658) 1099511627776 := root129_rup_cert (103942027658 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G036082P05AtanUp = N3.frac (51971013829) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (103942027658 : Int) * 549755813888 = (51971013829 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G036082P05AtanRatio) = q11EdgeS003G036082P05AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G036082P05AtanH0 : Rat := ((8920983807691082920917754851131174536614991042905812135197711058339919094616148449025185389081576482182257138326887187670933 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS003G036082P05AtanH1 : Rat := ((2453920267241423291751897646187741681988382328750085960488358003979522608717912095466729499499938043 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS003G036082P05AtanH2 : Rat := ((1216662905003608169316238464761321799909144996059323096697114351686386148213 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS003G036082P05AtanH3 : Rat := ((143690305833746557670730269046499409923168959355039 : Rat) / (693 * 2 ^ 160))
def q11EdgeS003G036082P05AtanH4 : Rat := ((13200948509739883945581095 : Rat) / (99 * 2 ^ 80))
def q11EdgeS003G036082P05AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G036082P05AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G036082P05AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G036082P05AtanP1 : Rat := ((10803945113448552909649 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G036082P05AtanP2 : Rat := ((116725230014408864801449687903428583957303201 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G036082P05AtanP3 : Rat := ((1261092978430331016007911953441051783772381968960330946591851486449 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G036082P05AtanP4 : Rat := ((13624779321916656116183853692778294255988550073332268754998277922194212678017784644846401 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G036082P05AtanP5 : Rat := ((147201367976836345047917351649989874991592883775928724418988160552122886573537459071968316403803240261235823249 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G036082P05AtanP6 : Rat := ((1590355500246283329191551497191948456825178122225390896653786416687341658571760429159394630375133391850409415360436883519890830629601 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G036082P05AtanH6_exact : hsum (-q11EdgeS003G036082P05AtanDown ^ 2) 6 0 = q11EdgeS003G036082P05AtanH6 := by
  have hBridge1 : q11EdgeS003G036082P05AtanDown = N3.frac (103942027657) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (103942027657 : Int) * (103942027657 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10803945113448552909649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G036082P05AtanDown * q11EdgeS003G036082P05AtanDown) = N3.frac (10803945113448552909649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G036082P05AtanDown ^ 2) = (q11EdgeS003G036082P05AtanDown * q11EdgeS003G036082P05AtanDown) := pow_two q11EdgeS003G036082P05AtanDown
  have hBridge8 : (q11EdgeS003G036082P05AtanDown ^ 2) = N3.frac (10803945113448552909649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G036082P05AtanDown ^ 2)) = N3.frac (-10803945113448552909649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10803945113448552909649) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G036082P05AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G036082P05AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G036082P05AtanH5_exact : hsum (-q11EdgeS003G036082P05AtanDown ^ 2) 5 1 = q11EdgeS003G036082P05AtanH5 := by
  have hBridge1 : q11EdgeS003G036082P05AtanDown = N3.frac (103942027657) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (103942027657 : Int) * (103942027657 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10803945113448552909649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G036082P05AtanDown * q11EdgeS003G036082P05AtanDown) = N3.frac (10803945113448552909649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G036082P05AtanDown ^ 2) = (q11EdgeS003G036082P05AtanDown * q11EdgeS003G036082P05AtanDown) := pow_two q11EdgeS003G036082P05AtanDown
  have hBridge8 : (q11EdgeS003G036082P05AtanDown ^ 2) = N3.frac (10803945113448552909649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G036082P05AtanDown ^ 2)) = N3.frac (-10803945113448552909649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10803945113448552909649) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G036082P05AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G036082P05AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-10803945113448552909649 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G036082P05AtanDown ^ 2)) * q11EdgeS003G036082P05AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G036082P05AtanDown ^ 2)) * q11EdgeS003G036082P05AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G036082P05AtanDown ^ 2)) * q11EdgeS003G036082P05AtanH6)) = q11EdgeS003G036082P05AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G036082P05AtanDown ^ 2) 5 0 q11EdgeS003G036082P05AtanH6 q11EdgeS003G036082P05AtanH5 q11EdgeS003G036082P05AtanH6_exact hBridge33
private theorem root158SharedFracBridge_ae877bb2dab68aaf : q11EdgeS003G036082P05AtanH4 = N3.frac (13200948509739883945581095) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G036082P05AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G036082P05AtanH4_exact : hsum (-q11EdgeS003G036082P05AtanDown ^ 2) 4 2 = q11EdgeS003G036082P05AtanH4 := by
  have hBridge1 : q11EdgeS003G036082P05AtanDown = N3.frac (103942027657) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (103942027657 : Int) * (103942027657 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10803945113448552909649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G036082P05AtanDown * q11EdgeS003G036082P05AtanDown) = N3.frac (10803945113448552909649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G036082P05AtanDown ^ 2) = (q11EdgeS003G036082P05AtanDown * q11EdgeS003G036082P05AtanDown) := pow_two q11EdgeS003G036082P05AtanDown
  have hBridge8 : (q11EdgeS003G036082P05AtanDown ^ 2) = N3.frac (10803945113448552909649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G036082P05AtanDown ^ 2)) = N3.frac (-10803945113448552909649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10803945113448552909649) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G036082P05AtanH4 = N3.frac (13200948509739883945581095) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ae877bb2dab68aaf
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G036082P05AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-10803945113448552909649 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-10803945113448552909649 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G036082P05AtanDown ^ 2)) * q11EdgeS003G036082P05AtanH5) = N3.frac (-10803945113448552909649) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-10803945113448552909649 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13200948509739883945581095 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G036082P05AtanDown ^ 2)) * q11EdgeS003G036082P05AtanH5)) = N3.frac (13200948509739883945581095) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13200948509739883945581095 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13200948509739883945581095 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G036082P05AtanDown ^ 2)) * q11EdgeS003G036082P05AtanH5)) = q11EdgeS003G036082P05AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G036082P05AtanDown ^ 2) 4 1 q11EdgeS003G036082P05AtanH5 q11EdgeS003G036082P05AtanH4 q11EdgeS003G036082P05AtanH5_exact hBridge33
private theorem root158SharedFracBridge_c98433aa799c9e21 : q11EdgeS003G036082P05AtanH3 = N3.frac (143690305833746557670730269046499409923168959355039) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G036082P05AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G036082P05AtanH3_exact : hsum (-q11EdgeS003G036082P05AtanDown ^ 2) 3 3 = q11EdgeS003G036082P05AtanH3 := by
  have hBridge1 : q11EdgeS003G036082P05AtanDown = N3.frac (103942027657) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (103942027657 : Int) * (103942027657 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10803945113448552909649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G036082P05AtanDown * q11EdgeS003G036082P05AtanDown) = N3.frac (10803945113448552909649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G036082P05AtanDown ^ 2) = (q11EdgeS003G036082P05AtanDown * q11EdgeS003G036082P05AtanDown) := pow_two q11EdgeS003G036082P05AtanDown
  have hBridge8 : (q11EdgeS003G036082P05AtanDown ^ 2) = N3.frac (10803945113448552909649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G036082P05AtanDown ^ 2)) = N3.frac (-10803945113448552909649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10803945113448552909649) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G036082P05AtanH3 = N3.frac (143690305833746557670730269046499409923168959355039) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c98433aa799c9e21
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G036082P05AtanH4 = N3.frac (13200948509739883945581095) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ae877bb2dab68aaf
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-10803945113448552909649 : Int) * (13200948509739883945581095 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-142622323144690175919218484630372717538337485655 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G036082P05AtanDown ^ 2)) * q11EdgeS003G036082P05AtanH4) = N3.frac (-142622323144690175919218484630372717538337485655) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-142622323144690175919218484630372717538337485655 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143690305833746557670730269046499409923168959355039 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G036082P05AtanDown ^ 2)) * q11EdgeS003G036082P05AtanH4)) = N3.frac (143690305833746557670730269046499409923168959355039) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143690305833746557670730269046499409923168959355039 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143690305833746557670730269046499409923168959355039 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G036082P05AtanDown ^ 2)) * q11EdgeS003G036082P05AtanH4)) = q11EdgeS003G036082P05AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G036082P05AtanDown ^ 2) 3 2 q11EdgeS003G036082P05AtanH4 q11EdgeS003G036082P05AtanH3 q11EdgeS003G036082P05AtanH4_exact hBridge33
private theorem root158SharedFracBridge_d5e3f4b8bf0ecab8 : q11EdgeS003G036082P05AtanH2 = N3.frac (1216662905003608169316238464761321799909144996059323096697114351686386148213) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G036082P05AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G036082P05AtanH2_exact : hsum (-q11EdgeS003G036082P05AtanDown ^ 2) 2 4 = q11EdgeS003G036082P05AtanH2 := by
  have hBridge1 : q11EdgeS003G036082P05AtanDown = N3.frac (103942027657) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (103942027657 : Int) * (103942027657 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10803945113448552909649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G036082P05AtanDown * q11EdgeS003G036082P05AtanDown) = N3.frac (10803945113448552909649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G036082P05AtanDown ^ 2) = (q11EdgeS003G036082P05AtanDown * q11EdgeS003G036082P05AtanDown) := pow_two q11EdgeS003G036082P05AtanDown
  have hBridge8 : (q11EdgeS003G036082P05AtanDown ^ 2) = N3.frac (10803945113448552909649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G036082P05AtanDown ^ 2)) = N3.frac (-10803945113448552909649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10803945113448552909649) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G036082P05AtanH2 = N3.frac (1216662905003608169316238464761321799909144996059323096697114351686386148213) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_d5e3f4b8bf0ecab8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G036082P05AtanH3 = N3.frac (143690305833746557670730269046499409923168959355039) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c98433aa799c9e21
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-10803945113448552909649 : Int) * (143690305833746557670730269046499409923168959355039 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-1552422177562434216997340650704146311860268895096168256231749161879871311 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G036082P05AtanDown ^ 2)) * q11EdgeS003G036082P05AtanH3) = N3.frac (-1552422177562434216997340650704146311860268895096168256231749161879871311) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-1552422177562434216997340650704146311860268895096168256231749161879871311 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1216662905003608169316238464761321799909144996059323096697114351686386148213 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G036082P05AtanDown ^ 2)) * q11EdgeS003G036082P05AtanH3)) = N3.frac (1216662905003608169316238464761321799909144996059323096697114351686386148213) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1216662905003608169316238464761321799909144996059323096697114351686386148213 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1216662905003608169316238464761321799909144996059323096697114351686386148213 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G036082P05AtanDown ^ 2)) * q11EdgeS003G036082P05AtanH3)) = q11EdgeS003G036082P05AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G036082P05AtanDown ^ 2) 2 3 q11EdgeS003G036082P05AtanH3 q11EdgeS003G036082P05AtanH2 q11EdgeS003G036082P05AtanH3_exact hBridge33
private theorem root158SharedFracBridge_6da69516d55e44b8 : q11EdgeS003G036082P05AtanH1 = N3.frac (2453920267241423291751897646187741681988382328750085960488358003979522608717912095466729499499938043) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G036082P05AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G036082P05AtanH1_exact : hsum (-q11EdgeS003G036082P05AtanDown ^ 2) 1 5 = q11EdgeS003G036082P05AtanH1 := by
  have hBridge1 : q11EdgeS003G036082P05AtanDown = N3.frac (103942027657) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (103942027657 : Int) * (103942027657 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10803945113448552909649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G036082P05AtanDown * q11EdgeS003G036082P05AtanDown) = N3.frac (10803945113448552909649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G036082P05AtanDown ^ 2) = (q11EdgeS003G036082P05AtanDown * q11EdgeS003G036082P05AtanDown) := pow_two q11EdgeS003G036082P05AtanDown
  have hBridge8 : (q11EdgeS003G036082P05AtanDown ^ 2) = N3.frac (10803945113448552909649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G036082P05AtanDown ^ 2)) = N3.frac (-10803945113448552909649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10803945113448552909649) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G036082P05AtanH1 = N3.frac (2453920267241423291751897646187741681988382328750085960488358003979522608717912095466729499499938043) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_6da69516d55e44b8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G036082P05AtanH2 = N3.frac (1216662905003608169316238464761321799909144996059323096697114351686386148213) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_d5e3f4b8bf0ecab8
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-10803945113448552909649 : Int) * (1216662905003608169316238464761321799909144996059323096697114351686386148213 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-13144759247227853414352424438091010377741394571847988800475053055141174558727739809791710911807237 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G036082P05AtanDown ^ 2)) * q11EdgeS003G036082P05AtanH2) = N3.frac (-13144759247227853414352424438091010377741394571847988800475053055141174558727739809791710911807237) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-13144759247227853414352424438091010377741394571847988800475053055141174558727739809791710911807237 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2453920267241423291751897646187741681988382328750085960488358003979522608717912095466729499499938043 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G036082P05AtanDown ^ 2)) * q11EdgeS003G036082P05AtanH2)) = N3.frac (2453920267241423291751897646187741681988382328750085960488358003979522608717912095466729499499938043) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2453920267241423291751897646187741681988382328750085960488358003979522608717912095466729499499938043 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2453920267241423291751897646187741681988382328750085960488358003979522608717912095466729499499938043 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G036082P05AtanDown ^ 2)) * q11EdgeS003G036082P05AtanH2)) = q11EdgeS003G036082P05AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G036082P05AtanDown ^ 2) 1 4 q11EdgeS003G036082P05AtanH2 q11EdgeS003G036082P05AtanH1 q11EdgeS003G036082P05AtanH2_exact hBridge33
private theorem root158SharedFracBridge_508d8ab47dfc826b : q11EdgeS003G036082P05AtanH0 = N3.frac (8920983807691082920917754851131174536614991042905812135197711058339919094616148449025185389081576482182257138326887187670933) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G036082P05AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G036082P05AtanH0_exact : hsum (-q11EdgeS003G036082P05AtanDown ^ 2) 0 6 = q11EdgeS003G036082P05AtanH0 := by
  have hBridge1 : q11EdgeS003G036082P05AtanDown = N3.frac (103942027657) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (103942027657 : Int) * (103942027657 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10803945113448552909649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G036082P05AtanDown * q11EdgeS003G036082P05AtanDown) = N3.frac (10803945113448552909649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G036082P05AtanDown ^ 2) = (q11EdgeS003G036082P05AtanDown * q11EdgeS003G036082P05AtanDown) := pow_two q11EdgeS003G036082P05AtanDown
  have hBridge8 : (q11EdgeS003G036082P05AtanDown ^ 2) = N3.frac (10803945113448552909649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G036082P05AtanDown ^ 2)) = N3.frac (-10803945113448552909649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10803945113448552909649) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G036082P05AtanH0 = N3.frac (8920983807691082920917754851131174536614991042905812135197711058339919094616148449025185389081576482182257138326887187670933) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_508d8ab47dfc826b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G036082P05AtanH1 = N3.frac (2453920267241423291751897646187741681988382328750085960488358003979522608717912095466729499499938043) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_6da69516d55e44b8
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-10803945113448552909649 : Int) * (2453920267241423291751897646187741681988382328750085960488358003979522608717912095466729499499938043 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-26512019880055342240005079859261607937439529247447336760523612073424915672206290366535760034101103743147352558682876876907 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G036082P05AtanDown ^ 2)) * q11EdgeS003G036082P05AtanH1) = N3.frac (-26512019880055342240005079859261607937439529247447336760523612073424915672206290366535760034101103743147352558682876876907) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-26512019880055342240005079859261607937439529247447336760523612073424915672206290366535760034101103743147352558682876876907 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8920983807691082920917754851131174536614991042905812135197711058339919094616148449025185389081576482182257138326887187670933 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G036082P05AtanDown ^ 2)) * q11EdgeS003G036082P05AtanH1)) = N3.frac (8920983807691082920917754851131174536614991042905812135197711058339919094616148449025185389081576482182257138326887187670933) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8920983807691082920917754851131174536614991042905812135197711058339919094616148449025185389081576482182257138326887187670933 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8920983807691082920917754851131174536614991042905812135197711058339919094616148449025185389081576482182257138326887187670933 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G036082P05AtanDown ^ 2)) * q11EdgeS003G036082P05AtanH1)) = q11EdgeS003G036082P05AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G036082P05AtanDown ^ 2) 0 5 q11EdgeS003G036082P05AtanH1 q11EdgeS003G036082P05AtanH0 q11EdgeS003G036082P05AtanH1_exact hBridge33
theorem q11EdgeS003G036082P05AtanP0_exact : (q11EdgeS003G036082P05AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G036082P05AtanP0 := by
  have hBridge1 : q11EdgeS003G036082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G036082P05AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_c9fb311dfc6e4593 : q11EdgeS003G036082P05AtanP1 = N3.frac (10803945113448552909649) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G036082P05AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G036082P05AtanP1_exact : (q11EdgeS003G036082P05AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G036082P05AtanP1 := by
  have hBridge1 : q11EdgeS003G036082P05AtanP1 = N3.frac (10803945113448552909649) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_c9fb311dfc6e4593
  have hBridge2 : q11EdgeS003G036082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G036082P05AtanDown = N3.frac (103942027657) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (103942027657 : Int) * (103942027657 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10803945113448552909649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G036082P05AtanDown * q11EdgeS003G036082P05AtanDown) = N3.frac (10803945113448552909649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G036082P05AtanDown ^ 2) = (q11EdgeS003G036082P05AtanDown * q11EdgeS003G036082P05AtanDown) := pow_two q11EdgeS003G036082P05AtanDown
  have hBridge10 : (q11EdgeS003G036082P05AtanDown ^ 2) = N3.frac (10803945113448552909649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (10803945113448552909649 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10803945113448552909649 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G036082P05AtanP0 * (q11EdgeS003G036082P05AtanDown ^ 2)) = N3.frac (10803945113448552909649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10803945113448552909649 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (10803945113448552909649 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G036082P05AtanP0 * (q11EdgeS003G036082P05AtanDown ^ 2)) = q11EdgeS003G036082P05AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G036082P05AtanDown ^ 2) 0 q11EdgeS003G036082P05AtanP0 q11EdgeS003G036082P05AtanP1 q11EdgeS003G036082P05AtanP0_exact hBridge19
private theorem root158SharedFracBridge_8d79caed3d4f947c : q11EdgeS003G036082P05AtanP2 = N3.frac (116725230014408864801449687903428583957303201) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G036082P05AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G036082P05AtanP2_exact : (q11EdgeS003G036082P05AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G036082P05AtanP2 := by
  have hBridge1 : q11EdgeS003G036082P05AtanP2 = N3.frac (116725230014408864801449687903428583957303201) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_8d79caed3d4f947c
  have hBridge2 : q11EdgeS003G036082P05AtanP1 = N3.frac (10803945113448552909649) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_c9fb311dfc6e4593
  have hBridge3 : q11EdgeS003G036082P05AtanDown = N3.frac (103942027657) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (103942027657 : Int) * (103942027657 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10803945113448552909649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G036082P05AtanDown * q11EdgeS003G036082P05AtanDown) = N3.frac (10803945113448552909649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G036082P05AtanDown ^ 2) = (q11EdgeS003G036082P05AtanDown * q11EdgeS003G036082P05AtanDown) := pow_two q11EdgeS003G036082P05AtanDown
  have hBridge10 : (q11EdgeS003G036082P05AtanDown ^ 2) = N3.frac (10803945113448552909649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (10803945113448552909649 : Int) * (10803945113448552909649 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (116725230014408864801449687903428583957303201 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G036082P05AtanP1 * (q11EdgeS003G036082P05AtanDown ^ 2)) = N3.frac (116725230014408864801449687903428583957303201) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (116725230014408864801449687903428583957303201 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (116725230014408864801449687903428583957303201 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G036082P05AtanP1 * (q11EdgeS003G036082P05AtanDown ^ 2)) = q11EdgeS003G036082P05AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G036082P05AtanDown ^ 2) 1 q11EdgeS003G036082P05AtanP1 q11EdgeS003G036082P05AtanP2 q11EdgeS003G036082P05AtanP1_exact hBridge19
private theorem root158SharedFracBridge_4de8faa839e36ebc : q11EdgeS003G036082P05AtanP3 = N3.frac (1261092978430331016007911953441051783772381968960330946591851486449) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G036082P05AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G036082P05AtanP3_exact : (q11EdgeS003G036082P05AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G036082P05AtanP3 := by
  have hBridge1 : q11EdgeS003G036082P05AtanP3 = N3.frac (1261092978430331016007911953441051783772381968960330946591851486449) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_4de8faa839e36ebc
  have hBridge2 : q11EdgeS003G036082P05AtanP2 = N3.frac (116725230014408864801449687903428583957303201) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_8d79caed3d4f947c
  have hBridge3 : q11EdgeS003G036082P05AtanDown = N3.frac (103942027657) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (103942027657 : Int) * (103942027657 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10803945113448552909649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G036082P05AtanDown * q11EdgeS003G036082P05AtanDown) = N3.frac (10803945113448552909649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G036082P05AtanDown ^ 2) = (q11EdgeS003G036082P05AtanDown * q11EdgeS003G036082P05AtanDown) := pow_two q11EdgeS003G036082P05AtanDown
  have hBridge10 : (q11EdgeS003G036082P05AtanDown ^ 2) = N3.frac (10803945113448552909649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (116725230014408864801449687903428583957303201 : Int) * (10803945113448552909649 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (1261092978430331016007911953441051783772381968960330946591851486449 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G036082P05AtanP2 * (q11EdgeS003G036082P05AtanDown ^ 2)) = N3.frac (1261092978430331016007911953441051783772381968960330946591851486449) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1261092978430331016007911953441051783772381968960330946591851486449 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (1261092978430331016007911953441051783772381968960330946591851486449 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G036082P05AtanP2 * (q11EdgeS003G036082P05AtanDown ^ 2)) = q11EdgeS003G036082P05AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G036082P05AtanDown ^ 2) 2 q11EdgeS003G036082P05AtanP2 q11EdgeS003G036082P05AtanP3 q11EdgeS003G036082P05AtanP2_exact hBridge19
private theorem root158SharedFracBridge_83db2837884a8a36 : q11EdgeS003G036082P05AtanP4 = N3.frac (13624779321916656116183853692778294255988550073332268754998277922194212678017784644846401) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G036082P05AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G036082P05AtanP4_exact : (q11EdgeS003G036082P05AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G036082P05AtanP4 := by
  have hBridge1 : q11EdgeS003G036082P05AtanP4 = N3.frac (13624779321916656116183853692778294255988550073332268754998277922194212678017784644846401) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_83db2837884a8a36
  have hBridge2 : q11EdgeS003G036082P05AtanP3 = N3.frac (1261092978430331016007911953441051783772381968960330946591851486449) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_4de8faa839e36ebc
  have hBridge3 : q11EdgeS003G036082P05AtanDown = N3.frac (103942027657) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (103942027657 : Int) * (103942027657 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10803945113448552909649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G036082P05AtanDown * q11EdgeS003G036082P05AtanDown) = N3.frac (10803945113448552909649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G036082P05AtanDown ^ 2) = (q11EdgeS003G036082P05AtanDown * q11EdgeS003G036082P05AtanDown) := pow_two q11EdgeS003G036082P05AtanDown
  have hBridge10 : (q11EdgeS003G036082P05AtanDown ^ 2) = N3.frac (10803945113448552909649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1261092978430331016007911953441051783772381968960330946591851486449 : Int) * (10803945113448552909649 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (13624779321916656116183853692778294255988550073332268754998277922194212678017784644846401 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G036082P05AtanP3 * (q11EdgeS003G036082P05AtanDown ^ 2)) = N3.frac (13624779321916656116183853692778294255988550073332268754998277922194212678017784644846401) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (13624779321916656116183853692778294255988550073332268754998277922194212678017784644846401 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (13624779321916656116183853692778294255988550073332268754998277922194212678017784644846401 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G036082P05AtanP3 * (q11EdgeS003G036082P05AtanDown ^ 2)) = q11EdgeS003G036082P05AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G036082P05AtanDown ^ 2) 3 q11EdgeS003G036082P05AtanP3 q11EdgeS003G036082P05AtanP4 q11EdgeS003G036082P05AtanP3_exact hBridge19
private theorem root158SharedFracBridge_8c9cbabe2b3c7906 : q11EdgeS003G036082P05AtanP5 = N3.frac (147201367976836345047917351649989874991592883775928724418988160552122886573537459071968316403803240261235823249) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G036082P05AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G036082P05AtanP5_exact : (q11EdgeS003G036082P05AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G036082P05AtanP5 := by
  have hBridge1 : q11EdgeS003G036082P05AtanP5 = N3.frac (147201367976836345047917351649989874991592883775928724418988160552122886573537459071968316403803240261235823249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_8c9cbabe2b3c7906
  have hBridge2 : q11EdgeS003G036082P05AtanP4 = N3.frac (13624779321916656116183853692778294255988550073332268754998277922194212678017784644846401) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_83db2837884a8a36
  have hBridge3 : q11EdgeS003G036082P05AtanDown = N3.frac (103942027657) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (103942027657 : Int) * (103942027657 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10803945113448552909649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G036082P05AtanDown * q11EdgeS003G036082P05AtanDown) = N3.frac (10803945113448552909649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G036082P05AtanDown ^ 2) = (q11EdgeS003G036082P05AtanDown * q11EdgeS003G036082P05AtanDown) := pow_two q11EdgeS003G036082P05AtanDown
  have hBridge10 : (q11EdgeS003G036082P05AtanDown ^ 2) = N3.frac (10803945113448552909649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (13624779321916656116183853692778294255988550073332268754998277922194212678017784644846401 : Int) * (10803945113448552909649 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (147201367976836345047917351649989874991592883775928724418988160552122886573537459071968316403803240261235823249 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G036082P05AtanP4 * (q11EdgeS003G036082P05AtanDown ^ 2)) = N3.frac (147201367976836345047917351649989874991592883775928724418988160552122886573537459071968316403803240261235823249) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (147201367976836345047917351649989874991592883775928724418988160552122886573537459071968316403803240261235823249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (147201367976836345047917351649989874991592883775928724418988160552122886573537459071968316403803240261235823249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G036082P05AtanP4 * (q11EdgeS003G036082P05AtanDown ^ 2)) = q11EdgeS003G036082P05AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G036082P05AtanDown ^ 2) 4 q11EdgeS003G036082P05AtanP4 q11EdgeS003G036082P05AtanP5 q11EdgeS003G036082P05AtanP4_exact hBridge19
private theorem root158SharedFracBridge_421a2ea9508e4c60 : q11EdgeS003G036082P05AtanP6 = N3.frac (1590355500246283329191551497191948456825178122225390896653786416687341658571760429159394630375133391850409415360436883519890830629601) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G036082P05AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G036082P05AtanP6_exact : (q11EdgeS003G036082P05AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G036082P05AtanP6 := by
  have hBridge1 : q11EdgeS003G036082P05AtanP6 = N3.frac (1590355500246283329191551497191948456825178122225390896653786416687341658571760429159394630375133391850409415360436883519890830629601) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_421a2ea9508e4c60
  have hBridge2 : q11EdgeS003G036082P05AtanP5 = N3.frac (147201367976836345047917351649989874991592883775928724418988160552122886573537459071968316403803240261235823249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_8c9cbabe2b3c7906
  have hBridge3 : q11EdgeS003G036082P05AtanDown = N3.frac (103942027657) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (103942027657 : Int) * (103942027657 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10803945113448552909649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G036082P05AtanDown * q11EdgeS003G036082P05AtanDown) = N3.frac (10803945113448552909649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G036082P05AtanDown ^ 2) = (q11EdgeS003G036082P05AtanDown * q11EdgeS003G036082P05AtanDown) := pow_two q11EdgeS003G036082P05AtanDown
  have hBridge10 : (q11EdgeS003G036082P05AtanDown ^ 2) = N3.frac (10803945113448552909649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (147201367976836345047917351649989874991592883775928724418988160552122886573537459071968316403803240261235823249 : Int) * (10803945113448552909649 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (1590355500246283329191551497191948456825178122225390896653786416687341658571760429159394630375133391850409415360436883519890830629601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G036082P05AtanP5 * (q11EdgeS003G036082P05AtanDown ^ 2)) = N3.frac (1590355500246283329191551497191948456825178122225390896653786416687341658571760429159394630375133391850409415360436883519890830629601) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1590355500246283329191551497191948456825178122225390896653786416687341658571760429159394630375133391850409415360436883519890830629601 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (1590355500246283329191551497191948456825178122225390896653786416687341658571760429159394630375133391850409415360436883519890830629601 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G036082P05AtanP5 * (q11EdgeS003G036082P05AtanDown ^ 2)) = q11EdgeS003G036082P05AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G036082P05AtanDown ^ 2) 5 q11EdgeS003G036082P05AtanP5 q11EdgeS003G036082P05AtanP6 q11EdgeS003G036082P05AtanP5_exact hBridge19
def q11EdgeS003G036082P05AtanSeries : QI := ⟨((1120994776225120385190010277492402469786296472841549470804176785559005806945116846535326635374505816396490474126384895587303405796109883683057654512549820189771 : Rat) / (3465 * 2 ^ 520)), ((1120994776236025364077890579380074473720492949958803416834982027454062449933494621924911717403866736076106056713576342192395779927289615668399663362733314323381 : Rat) / (3465 * 2 ^ 520))⟩
def q11EdgeS003G036082P05AtanShifted : QI := ⟨((384768503953646885411113731445141887772633025090038829036108116552834599113158815189343143163449801744549856425148028297235105259469563705883618881215650484574411404713413723 : Rat) / (330448150634765625 * 2 ^ 520)), ((384768503954686865242014574662993962071168254142207768009405601447592174742577149318263029672375601867785582947792394240961521451538733051590619283532937195735125459586757541 : Rat) / (330448150634765625 * 2 ^ 520))⟩
def q11EdgeS003G036082P05AtanPositive : QI := ⟨((1396875571311505206294367627480498226923403500775632736443500731373378375579322977805475889381461886708112634436657843790594572045363735825878901637898981584532945289039858779 : Rat) / (330448150634765625 * 2 ^ 520)), ((1396875571312545186130939619926530367011736580977555490948013548612905560956521114229622327692658785497683626394256838686584899417683902994609370937182014739158551017961796517 : Rat) / (330448150634765625 * 2 ^ 520))⟩
def q11EdgeS003G036082P05AtanValue : QI := ⟨((677058948467 : Rat) / 549755813888), ((169264737117 : Rat) / 137438953472)⟩
private theorem root158SharedFracBridge_ba6fbd96bc501b1b : q11EdgeS003G036082P05AtanSeries.lo = N3.frac (1120994776225120385190010277492402469786296472841549470804176785559005806945116846535326635374505816396490474126384895587303405796109883683057654512549820189771) (((3465 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G036082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_60909d7c5a25187d : q11EdgeS003G036082P05AtanSeries.hi = N3.frac (1120994776236025364077890579380074473720492949958803416834982027454062449933494621924911717403866736076106056713576342192395779927289615668399663362733314323381) (((3465 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G036082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G036082P05AtanSeries_exact : atser q11EdgeS003G036082P05AtanRatio = q11EdgeS003G036082P05AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G036082P05AtanRatio q11EdgeS003G036082P05AtanDown q11EdgeS003G036082P05AtanUp q11EdgeS003G036082P05AtanH0 q11EdgeS003G036082P05AtanP6 q11EdgeS003G036082P05AtanSeries
    q11EdgeS003G036082P05AtanDown_exact q11EdgeS003G036082P05AtanUp_exact q11EdgeS003G036082P05AtanH0_exact q11EdgeS003G036082P05AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G036082P05AtanDown = N3.frac (103942027657) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G036082P05AtanUp = N3.frac (51971013829) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G036082P05AtanH0 = N3.frac (8920983807691082920917754851131174536614991042905812135197711058339919094616148449025185389081576482182257138326887187670933) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_508d8ab47dfc826b
  have hBridge7 : q11EdgeS003G036082P05AtanP6 = N3.frac (1590355500246283329191551497191948456825178122225390896653786416687341658571760429159394630375133391850409415360436883519890830629601) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_421a2ea9508e4c60
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (103942027657 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 103942027657 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G036082P05AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (103942027657 : Int) * (8920983807691082920917754851131174536614991042905812135197711058339919094616148449025185389081576482182257138326887187670933 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (927265145666675710278313618558622461419729558142523198602766705989062611039734101887393474401469528540148939186658982767611067300993981 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G036082P05AtanDown * q11EdgeS003G036082P05AtanH0) = N3.frac (927265145666675710278313618558622461419729558142523198602766705989062611039734101887393474401469528540148939186658982767611067300993981) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (103942027657 : Int) * (1590355500246283329191551497191948456825178122225390896653786416687341658571760429159394630375133391850409415360436883519890830629601 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (165304775391061252114286281171865264337041134794302906967623896477086592997074173646863985931829407300779473858167731170427380226922689864874857 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G036082P05AtanDown * q11EdgeS003G036082P05AtanP6) = N3.frac (165304775391061252114286281171865264337041134794302906967623896477086592997074173646863985931829407300779473858167731170427380226922689864874857) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (165304775391061252114286281171865264337041134794302906967623896477086592997074173646863985931829407300779473858167731170427380226922689864874857 : Int) * 1 * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (12715751953158557854945098551681943410541625753407915920586453575160507153621090280527998917833031330829190296782133166955952325147899220374989 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G036082P05AtanDown * q11EdgeS003G036082P05AtanP6) / (13 : Rat)) = N3.frac (12715751953158557854945098551681943410541625753407915920586453575160507153621090280527998917833031330829190296782133166955952325147899220374989) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt31 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : ((927265145666675710278313618558622461419729558142523198602766705989062611039734101887393474401469528540148939186658982767611067300993981 : Int) * ((1 * 2 ^ 520 : Nat) : Int) - (12715751953158557854945098551681943410541625753407915920586453575160507153621090280527998917833031330829190296782133166955952325147899220374989 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((3465 * 2 ^ 520 : Nat) : Int) : Int) = (1120994776225120385190010277492402469786296472841549470804176785559005806945116846535326635374505816396490474126384895587303405796109883683057654512549820189771 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((1 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G036082P05AtanDown * q11EdgeS003G036082P05AtanH0) - ((q11EdgeS003G036082P05AtanDown * q11EdgeS003G036082P05AtanP6) / (13 : Rat))) = N3.frac (1120994776225120385190010277492402469786296472841549470804176785559005806945116846535326635374505816396490474126384895587303405796109883683057654512549820189771) (((3465 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt36 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt37 : ((927265145666675710278313618558622461419729558142523198602766705989062611039734101887393474401469528540148939186658982767611067300993981 : Int) * ((1 * 2 ^ 520 : Nat) : Int) + (12715751953158557854945098551681943410541625753407915920586453575160507153621090280527998917833031330829190296782133166955952325147899220374989 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((3465 * 2 ^ 520 : Nat) : Int) : Int) = (1120994776225208505351045666298337239319259628709384524270647902416335471068392708849901229530149875428991057033507541876060105978956888432670929454147018863541 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((1 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G036082P05AtanDown * q11EdgeS003G036082P05AtanH0) + ((q11EdgeS003G036082P05AtanDown * q11EdgeS003G036082P05AtanP6) / (13 : Rat))) = N3.frac (1120994776225208505351045666298337239319259628709384524270647902416335471068392708849901229530149875428991057033507541876060105978956888432670929454147018863541) (((3465 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((51971013829 : Int) * 1099511627776 - (103942027657 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS003G036082P05AtanUp - q11EdgeS003G036082P05AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt47 : ((1120994776225208505351045666298337239319259628709384524270647902416335471068392708849901229530149875428991057033507541876060105978956888432670929454147018863541 : Int) * 1099511627776 + (1 : Int) * ((3465 * 2 ^ 520 : Nat) : Int)) * (((3465 * 2 ^ 520 : Nat) : Int) : Int) = (1120994776236025364077890579380074473720492949958803416834982027454062449933494621924911717403866736076106056713576342192395779927289615668399663362733314323381 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G036082P05AtanDown * q11EdgeS003G036082P05AtanH0) + ((q11EdgeS003G036082P05AtanDown * q11EdgeS003G036082P05AtanP6) / (13 : Rat))) + (q11EdgeS003G036082P05AtanUp - q11EdgeS003G036082P05AtanDown)) = N3.frac (1120994776236025364077890579380074473720492949958803416834982027454062449933494621924911717403866736076106056713576342192395779927289615668399663362733314323381) (((3465 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G036082P05AtanSeries.lo = N3.frac (1120994776225120385190010277492402469786296472841549470804176785559005806945116846535326635374505816396490474126384895587303405796109883683057654512549820189771) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ba6fbd96bc501b1b
  have hBridge52 : q11EdgeS003G036082P05AtanSeries.hi = N3.frac (1120994776236025364077890579380074473720492949958803416834982027454062449933494621924911717403866736076106056713576342192395779927289615668399663362733314323381) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_60909d7c5a25187d
  have hInt53 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt54 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt55 : (1120994776225120385190010277492402469786296472841549470804176785559005806945116846535326635374505816396490474126384895587303405796109883683057654512549820189771 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) = (1120994776225120385190010277492402469786296472841549470804176785559005806945116846535326635374505816396490474126384895587303405796109883683057654512549820189771 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G036082P05AtanDown * q11EdgeS003G036082P05AtanH0) - ((q11EdgeS003G036082P05AtanDown * q11EdgeS003G036082P05AtanP6) / (13 : Rat))) = q11EdgeS003G036082P05AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt58 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt59 : (1120994776236025364077890579380074473720492949958803416834982027454062449933494621924911717403866736076106056713576342192395779927289615668399663362733314323381 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) = (1120994776236025364077890579380074473720492949958803416834982027454062449933494621924911717403866736076106056713576342192395779927289615668399663362733314323381 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G036082P05AtanDown * q11EdgeS003G036082P05AtanH0) + ((q11EdgeS003G036082P05AtanDown * q11EdgeS003G036082P05AtanP6) / (13 : Rat))) + (q11EdgeS003G036082P05AtanUp - q11EdgeS003G036082P05AtanDown)) = q11EdgeS003G036082P05AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_a25159f09b75b2a9 : q11EdgeS003G036082P05AtanShifted.lo = N3.frac (384768503953646885411113731445141887772633025090038829036108116552834599113158815189343143163449801744549856425148028297235105259469563705883618881215650484574411404713413723) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G036082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_775c1098e58fb047 : q11EdgeS003G036082P05AtanShifted.hi = N3.frac (384768503954686865242014574662993962071168254142207768009405601447592174742577149318263029672375601867785582947792394240961521451538733051590619283532937195735125459586757541) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G036082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G036082P05AtanShifted_exact : atanS q11EdgeS003G036082P05AtanReduced = q11EdgeS003G036082P05AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G036082P05AtanReduced q11EdgeS003G036082P05AtanRatio q11EdgeS003G036082P05AtanIndex q11EdgeS003G036082P05AtanSeries q11EdgeS003G036082P05AtanShifted
    q11EdgeS003G036082P05AtanIndex_exact q11EdgeS003G036082P05AtanRatio_exact q11EdgeS003G036082P05AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G036082P05AtanSeries.lo = N3.frac (1120994776225120385190010277492402469786296472841549470804176785559005806945116846535326635374505816396490474126384895587303405796109883683057654512549820189771) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ba6fbd96bc501b1b
  have hBridge9 : q11EdgeS003G036082P05AtanSeries.hi = N3.frac (1120994776236025364077890579380074473720492949958803416834982027454062449933494621924911717403866736076106056713576342192395779927289615668399663362733314323381) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_60909d7c5a25187d
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt12 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt13 : ((244978663126864154172 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) + (1120994776225120385190010277492402469786296472841549470804176785559005806945116846535326635374505816396490474126384895587303405796109883683057654512549820189771 : Int) * 1000000000000000000000) * (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) = (384768503953646885411113731445141887772633025090038829036108116552834599113158815189343143163449801744549856425148028297235105259469563705883618881215650484574411404713413723 : Int) * 1000000000000000000000 * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G036082P05AtanSeries.lo) = N3.frac (384768503953646885411113731445141887772633025090038829036108116552834599113158815189343143163449801744549856425148028297235105259469563705883618881215650484574411404713413723) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt17 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt18 : ((244978663126864154174 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) + (1120994776236025364077890579380074473720492949958803416834982027454062449933494621924911717403866736076106056713576342192395779927289615668399663362733314323381 : Int) * 1000000000000000000000) * (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) = (384768503954686865242014574662993962071168254142207768009405601447592174742577149318263029672375601867785582947792394240961521451538733051590619283532937195735125459586757541 : Int) * 1000000000000000000000 * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G036082P05AtanSeries.hi) = N3.frac (384768503954686865242014574662993962071168254142207768009405601447592174742577149318263029672375601867785582947792394240961521451538733051590619283532937195735125459586757541) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G036082P05AtanShifted.lo = N3.frac (384768503953646885411113731445141887772633025090038829036108116552834599113158815189343143163449801744549856425148028297235105259469563705883618881215650484574411404713413723) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a25159f09b75b2a9
  have hBridge21 : q11EdgeS003G036082P05AtanShifted.hi = N3.frac (384768503954686865242014574662993962071168254142207768009405601447592174742577149318263029672375601867785582947792394240961521451538733051590619283532937195735125459586757541) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_775c1098e58fb047
  have hInt22 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt23 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt24 : (384768503953646885411113731445141887772633025090038829036108116552834599113158815189343143163449801744549856425148028297235105259469563705883618881215650484574411404713413723 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) = (384768503953646885411113731445141887772633025090038829036108116552834599113158815189343143163449801744549856425148028297235105259469563705883618881215650484574411404713413723 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G036082P05AtanSeries.lo) = q11EdgeS003G036082P05AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt27 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt28 : (384768503954686865242014574662993962071168254142207768009405601447592174742577149318263029672375601867785582947792394240961521451538733051590619283532937195735125459586757541 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) = (384768503954686865242014574662993962071168254142207768009405601447592174742577149318263029672375601867785582947792394240961521451538733051590619283532937195735125459586757541 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G036082P05AtanSeries.hi) = q11EdgeS003G036082P05AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G036082P05AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_ed8d7d20bb438c37 : q11EdgeS003G036082P05AtanPositive.lo = N3.frac (1396875571311505206294367627480498226923403500775632736443500731373378375579322977805475889381461886708112634436657843790594572045363735825878901637898981584532945289039858779) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G036082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_bf970f38e6b99c9d : q11EdgeS003G036082P05AtanPositive.hi = N3.frac (1396875571312545186130939619926530367011736580977555490948013548612905560956521114229622327692658785497683626394256838686584899417683902994609370937182014739158551017961796517) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G036082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G036082P05AtanPositive_exact : atanP q11EdgeS003G036082P05AtanMagnitude = q11EdgeS003G036082P05AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G036082P05AtanMagnitude q11EdgeS003G036082P05AtanReduced q11EdgeS003G036082P05AtanShifted q11EdgeS003G036082P05AtanPositive
    q11EdgeS003G036082P05AtanReduced_exact q11EdgeS003G036082P05AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G036082P05AtanMagnitude = N3.frac (57742487383038504637) (20375848215625000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (20375848215625000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20375848215624999999 rfl
  have hInt7 : (1 : Int) * 20375848215625000000 < (57742487383038504637 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 37366639167413504636 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G036082P05AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G036082P05AtanShifted.lo = N3.frac (384768503953646885411113731445141887772633025090038829036108116552834599113158815189343143163449801744549856425148028297235105259469563705883618881215650484574411404713413723) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a25159f09b75b2a9
  have hBridge24 : q11EdgeS003G036082P05AtanShifted.hi = N3.frac (384768503954686865242014574662993962071168254142207768009405601447592174742577149318263029672375601867785582947792394240961521451538733051590619283532937195735125459586757541) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_775c1098e58fb047
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt32 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt33 : ((157079632679489661923 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) - (384768503954686865242014574662993962071168254142207768009405601447592174742577149318263029672375601867785582947792394240961521451538733051590619283532937195735125459586757541 : Int) * 100000000000000000000) * (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) = (1396875571311505206294367627480498226923403500775632736443500731373378375579322977805475889381461886708112634436657843790594572045363735825878901637898981584532945289039858779 : Int) * 100000000000000000000 * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G036082P05AtanShifted.hi) = N3.frac (1396875571311505206294367627480498226923403500775632736443500731373378375579322977805475889381461886708112634436657843790594572045363735825878901637898981584532945289039858779) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt42 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt43 : ((314159265358979323847 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) - (384768503953646885411113731445141887772633025090038829036108116552834599113158815189343143163449801744549856425148028297235105259469563705883618881215650484574411404713413723 : Int) * 200000000000000000000) * (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) = (1396875571312545186130939619926530367011736580977555490948013548612905560956521114229622327692658785497683626394256838686584899417683902994609370937182014739158551017961796517 : Int) * 200000000000000000000 * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G036082P05AtanShifted.lo) = N3.frac (1396875571312545186130939619926530367011736580977555490948013548612905560956521114229622327692658785497683626394256838686584899417683902994609370937182014739158551017961796517) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G036082P05AtanPositive.lo = N3.frac (1396875571311505206294367627480498226923403500775632736443500731373378375579322977805475889381461886708112634436657843790594572045363735825878901637898981584532945289039858779) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ed8d7d20bb438c37
  have hBridge46 : q11EdgeS003G036082P05AtanPositive.hi = N3.frac (1396875571312545186130939619926530367011736580977555490948013548612905560956521114229622327692658785497683626394256838686584899417683902994609370937182014739158551017961796517) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bf970f38e6b99c9d
  have hInt47 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt48 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt49 : (1396875571311505206294367627480498226923403500775632736443500731373378375579322977805475889381461886708112634436657843790594572045363735825878901637898981584532945289039858779 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) = (1396875571311505206294367627480498226923403500775632736443500731373378375579322977805475889381461886708112634436657843790594572045363735825878901637898981584532945289039858779 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G036082P05AtanShifted.hi) = q11EdgeS003G036082P05AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt52 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt53 : (1396875571312545186130939619926530367011736580977555490948013548612905560956521114229622327692658785497683626394256838686584899417683902994609370937182014739158551017961796517 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) = (1396875571312545186130939619926530367011736580977555490948013548612905560956521114229622327692658785497683626394256838686584899417683902994609370937182014739158551017961796517 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G036082P05AtanShifted.lo) = q11EdgeS003G036082P05AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G036082P05AtanValue_exact : atanI q11EdgeS003G036082P05AtanArgument = q11EdgeS003G036082P05AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G036082P05AtanArgument q11EdgeS003G036082P05AtanMagnitude q11EdgeS003G036082P05AtanPositive q11EdgeS003G036082P05AtanValue
    q11EdgeS003G036082P05AtanMagnitude_exact q11EdgeS003G036082P05AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G036082P05AtanArgument = N3.frac (57742487383038504637) (20375848215625000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (20375848215625000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20375848215624999999 rfl
  have hInt7 : (0 : Int) * 20375848215625000000 ≤ (57742487383038504637 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 57742487383038504637 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G036082P05AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G036082P05AtanPositive.lo = N3.frac (1396875571311505206294367627480498226923403500775632736443500731373378375579322977805475889381461886708112634436657843790594572045363735825878901637898981584532945289039858779) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ed8d7d20bb438c37
  have hBridge10 : q11EdgeS003G036082P05AtanPositive.hi = N3.frac (1396875571312545186130939619926530367011736580977555490948013548612905560956521114229622327692658785497683626394256838686584899417683902994609370937182014739158551017961796517) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bf970f38e6b99c9d
  have hInt11 : 0 < ((330448150634765625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt12 : (1354117896934 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) ≤ (1396875571311505206294367627480498226923403500775632736443500731373378375579322977805475889381461886708112634436657843790594572045363735825878901637898981584532945289039858779 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 829461420853648732239679385734838848814635319448274261292867051990588137433952272247487143357963764831105317844566371544525319878710500379576920626658163451765938243453845504 rfl
  have hInt13 : (1396875571311505206294367627480498226923403500775632736443500731373378375579322977805475889381461886708112634436657843790594572045363735825878901637898981584532945289039858779 : Int) * 1099511627776 < ((1354117896934 : Int)+1) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 304768424782364425719890844215924257428431149505647688263093407054722223020267461019565943632962025621676918205633193060168459514438788313401414183060620548234061756546154495 rfl
  have hBridge14 : (rdn q11EdgeS003G036082P05AtanPositive.lo) = N3.frac (1354117896934) 1099511627776 := root129_rdn_cert (1354117896934 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((330448150634765625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt16 : ((1354117896936 : Int)-1) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) < (1396875571312545186130939619926530367011736580977555490948013548612905560956521114229622327692658785497683626394256838686584899417683902994609370937182014739158551017961796517 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 838701498181125444428483336720045181855615420764876332625037075632105310766698877917304691331363434388998732546207471630707350008832758349680479397915438308716702187957256191 rfl
  have hInt17 : (1396875571312545186130939619926530367011736580977555490948013548612905560956521114229622327692658785497683626394256838686584899417683902994609370937182014739158551017961796517 : Int) * 1099511627776 ≤ (1354117896936 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 295528347454887713531086893230717924387451048189045616930923383413205049687520855349748395659562356063783503503992092973986429384316530343297855411803345691283297812042743808 rfl
  have hBridge18 : (rup q11EdgeS003G036082P05AtanPositive.hi) = N3.frac (1354117896936) 1099511627776 := root129_rup_cert (1354117896936 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G036082P05AtanValue.lo = N3.frac (677058948467) (549755813888) := rfl
  have hBridge20 : q11EdgeS003G036082P05AtanValue.hi = N3.frac (169264737117) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1354117896934 : Int) * 549755813888 = (677058948467 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G036082P05AtanPositive.lo) = q11EdgeS003G036082P05AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1354117896936 : Int) * 137438953472 = (169264737117 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G036082P05AtanPositive.hi) = q11EdgeS003G036082P05AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G036082P05 : EV := ⟨⟨((-64311655385 : Rat) / 274877906944), ((-8038956923 : Rat) / 34359738368)⟩, ⟨((877245359837 : Rat) / 2199023255552), ((877245359839 : Rat) / 2199023255552)⟩, ⟨((677058948467 : Rat) / 549755813888), ((169264737117 : Rat) / 137438953472)⟩⟩
theorem q11EdgeS003G036082P05AtU_exact : edge q11EdgeS003G036082P05U q11EdgeS003G036082Y = q11EdgeS003G036082P05 := by
  refine q11Edge082_exact q11EdgeS003G036082P05U q11EdgeS003G036082Y q11EdgeS003G036082P05LogArgument q11EdgeS003G036082P05AtanArgument q11EdgeS003G036082P05LogValue q11EdgeS003G036082P05AtanValue q11EdgeS003G036082P05
    q11EdgeS003G036082P05LogArgument_exact q11EdgeS003G036082P05AtanArgument_exact q11EdgeS003G036082P05LogValue_exact q11EdgeS003G036082P05AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G036082P05U = N3.frac (57742487383038504637) (41089250991964002500) := rfl
  have hBridge5 : q11EdgeS003G036082Y = N3.frac (8150339286250000) (16435700396785601) := rfl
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
  have hInt17 : 0 < (41089250991964002500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 41089250991964002499 rfl
  have hInt18 : (0 : Int) * 41089250991964002500 ≤ (57742487383038504637 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 57742487383038504637 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G036082P05U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (16435700396785601 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16435700396785600 rfl
  have hInt22 : (0 : Int) * 16435700396785601 ≤ (8150339286250000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8150339286250000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G036082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G036082P05LogValue.lo = N3.frac (877245359837) (1099511627776) := rfl
  have hBridge25 : q11EdgeS003G036082P05LogValue.hi = N3.frac (877245359839) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (877245359837 : Int) * (2199023255552 : Int) = (877245359837 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G036082P05LogValue.lo) = N3.frac (877245359837) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (877245359839 : Int) * (2199023255552 : Int) = (877245359839 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G036082P05LogValue.hi) = N3.frac (877245359839) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G036082P05AtanValue.lo = N3.frac (677058948467) (549755813888) := rfl
  have hBridge37 : q11EdgeS003G036082P05AtanValue.hi = N3.frac (169264737117) (137438953472) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((877245359837 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1321777895715 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G036082P05LogValue.lo) - (1 : Rat)) = N3.frac (-1321777895715) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (41089250991964002500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (18071243696908385233588453376000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (57742487383038504637 : Int) * (-1321777895715 : Int) * (18071243696908385233588453376000 : Int) = (-15264548693300514368382825986091 : Int) * 41089250991964002500 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS003G036082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G036082P05LogValue.lo) - (1 : Rat))) = N3.frac (-15264548693300514368382825986091) (18071243696908385233588453376000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (16435700396785601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (564726365528387038549639168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (8150339286250000 : Int) * (677058948467 : Int) * (564726365528387038549639168 : Int) = (344891259174856519479921875 : Int) * 16435700396785601 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS003G036082Y * q11EdgeS003G036082P05AtanValue.lo) = N3.frac (344891259174856519479921875) (564726365528387038549639168) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (18071243696908385233588453376000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (564726365528387038549639168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (18071243696908385233588453376000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-15264548693300514368382825986091 : Int) * 564726365528387038549639168 + (344891259174856519479921875 : Int) * 18071243696908385233588453376000) * (18071243696908385233588453376000 : Int) = (-4228028399705105745025325986091 : Int) * 18071243696908385233588453376000 * 564726365528387038549639168 := rfl
  have hBridge57 : ((q11EdgeS003G036082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G036082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS003G036082Y * q11EdgeS003G036082P05AtanValue.lo)) = N3.frac (-4228028399705105745025325986091) (18071243696908385233588453376000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((877245359839 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1321777895713 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G036082P05LogValue.hi) - (1 : Rat)) = N3.frac (-1321777895713) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (41089250991964002500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (90356218484541926167942266880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (57742487383038504637 : Int) * (-1321777895713 : Int) * (90356218484541926167942266880000 : Int) = (-76322743466387086867148052921181 : Int) * 41089250991964002500 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS003G036082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G036082P05LogValue.hi) - (1 : Rat))) = N3.frac (-76322743466387086867148052921181) (90356218484541926167942266880000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (16435700396785601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (141181591382096759637409792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (8150339286250000 : Int) * (169264737117 : Int) * (141181591382096759637409792 : Int) = (86222814793841478921328125 : Int) * 16435700396785601 * 137438953472 := rfl
  have hBridge72 : (q11EdgeS003G036082Y * q11EdgeS003G036082P05AtanValue.hi) = N3.frac (86222814793841478921328125) (141181591382096759637409792) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (90356218484541926167942266880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (141181591382096759637409792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (90356218484541926167942266880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-76322743466387086867148052921181 : Int) * 141181591382096759637409792 + (86222814793841478921328125 : Int) * 90356218484541926167942266880000) * (90356218484541926167942266880000 : Int) = (-21140141998328540357498052921181 : Int) * 90356218484541926167942266880000 * 141181591382096759637409792 := rfl
  have hBridge77 : ((q11EdgeS003G036082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G036082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS003G036082Y * q11EdgeS003G036082P05AtanValue.hi)) = N3.frac (-21140141998328540357498052921181) (90356218484541926167942266880000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (18071243696908385233588453376000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-257246621540 : Int) * 18071243696908385233588453376000 ≤ (-4228028399705105745025325986091 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12784668146447972417859573776384 rfl
  have hInt80 : (-4228028399705105745025325986091 : Int) * 1099511627776 < ((-257246621540 : Int)+1) * 18071243696908385233588453376000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5286575550460412815728879599615 rfl
  have hBridge81 : (rdn ((q11EdgeS003G036082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G036082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS003G036082Y * q11EdgeS003G036082P05AtanValue.lo))) = N3.frac (-257246621540) 1099511627776 := root129_rdn_cert (-257246621540 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (90356218484541926167942266880000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-257246621536 : Int)-1) * 90356218484541926167942266880000 < (-21140141998328540357498052921181 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9445686022847896026896656236543 rfl
  have hInt84 : (-21140141998328540357498052921181 : Int) * 1099511627776 ≤ (-257246621536 : Int) * 90356218484541926167942266880000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 80910532461694030141045610643456 rfl
  have hBridge85 : (rup ((q11EdgeS003G036082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G036082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS003G036082Y * q11EdgeS003G036082P05AtanValue.hi))) = N3.frac (-257246621536) 1099511627776 := root129_rup_cert (-257246621536 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G036082P05.g.lo = N3.frac (-64311655385) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-257246621540 : Int) * 274877906944 = (-64311655385 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G036082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G036082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS003G036082Y * q11EdgeS003G036082P05AtanValue.lo))) = q11EdgeS003G036082P05.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G036082P05.g.hi = N3.frac (-8038956923) (34359738368) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-257246621536 : Int) * 34359738368 = (-8038956923 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G036082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G036082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS003G036082Y * q11EdgeS003G036082P05AtanValue.hi))) = q11EdgeS003G036082P05.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G036082P05.l.lo = N3.frac (877245359837) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (877245359837 : Int) * 2199023255552 = (877245359837 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G036082P05LogValue.lo) = q11EdgeS003G036082P05.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G036082P05.l.hi = N3.frac (877245359839) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (877245359839 : Int) * 2199023255552 = (877245359839 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G036082P05LogValue.hi) = q11EdgeS003G036082P05.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G036082P05.a.lo = N3.frac (677058948467) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (677058948467 : Int) * 549755813888 = (677058948467 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS003G036082P05AtanValue.lo = q11EdgeS003G036082P05.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G036082P05.a.hi = N3.frac (169264737117) (137438953472) := rfl
  have hInt112 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (169264737117 : Int) * 137438953472 = (169264737117 : Int) * 137438953472 := rfl
  have hBridge115 : q11EdgeS003G036082P05AtanValue.hi = q11EdgeS003G036082P05.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G036082P05_exact : edge (q11EdgeS003G036082X - pinnedEdge 5) q11EdgeS003G036082Y = q11EdgeS003G036082P05 := by
  rw [q11EdgeS003G036082P05U_exact]
  exact q11EdgeS003G036082P05AtU_exact

end Li2Lean.P0.Q11Data
end
