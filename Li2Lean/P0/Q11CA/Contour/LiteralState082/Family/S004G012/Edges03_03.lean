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
def q11EdgeS004G012082P03U : Rat := ((2118806480463021288999 : Rat) / 1389246026234492661250)
def q11EdgeS004G012082P03LogArgument : Rat := ((5402116009372474121308862791106295478422001 : Rat) / 1930004521408328671590440193180107251562500)
def q11EdgeS004G012082P03AtanArgument : Rat := ((2118806480463021288999 : Rat) / 955392645837500000000)
theorem q11EdgeS004G012082P03U_exact : q11EdgeS004G012082X - pinnedEdge 3 = q11EdgeS004G012082P03U := by
  have hBridge1 : q11EdgeS004G012082X = N3.frac (11948340987438316809121) (5556984104937970645000) := rfl
  have hBridge2 : pinnedEdge 3 = N3.frac (20) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5556984104937970645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1389246026234492661250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11948340987438316809121 : Int) * 32 - (20 : Int) * 5556984104937970645000) * (1389246026234492661250 : Int) = (2118806480463021288999 : Int) * 5556984104937970645000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G012082X - pinnedEdge 3) = N3.frac (2118806480463021288999) (1389246026234492661250) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G012082P03U = N3.frac (2118806480463021288999) (1389246026234492661250) := rfl
  have hInt9 : (1389246026234492661250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1389246026234492661250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2118806480463021288999 : Int) * 1389246026234492661250 = (2118806480463021288999 : Int) * 1389246026234492661250 := rfl
  have hBridge12 : (q11EdgeS004G012082X - pinnedEdge 3) = q11EdgeS004G012082P03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G012082P03LogArgument_exact : q11EdgeS004G012082P03U ^ 2 + q11EdgeS004G012082Y ^ 2 = q11EdgeS004G012082P03LogArgument := by
  have hBridge1 : q11EdgeS004G012082P03U = N3.frac (2118806480463021288999) (1389246026234492661250) := rfl
  have hInt2 : (1389246026234492661250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1389246026234492661250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1930004521408328671590440193180107251562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2118806480463021288999 : Int) * (2118806480463021288999 : Int) * (1930004521408328671590440193180107251562500 : Int) = (4489340901652095415232456541106295478422001 : Int) * 1389246026234492661250 * 1389246026234492661250 := rfl
  have hBridge6 : (q11EdgeS004G012082P03U * q11EdgeS004G012082P03U) = N3.frac (4489340901652095415232456541106295478422001) (1930004521408328671590440193180107251562500) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G012082P03U ^ 2) = (q11EdgeS004G012082P03U * q11EdgeS004G012082P03U) := pow_two q11EdgeS004G012082P03U
  have hBridge8 : (q11EdgeS004G012082P03U ^ 2) = N3.frac (4489340901652095415232456541106295478422001) (1930004521408328671590440193180107251562500) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G012082Y = N3.frac (764314116670000000) (1111396820987594129) := rfl
  have hInt10 : (1111396820987594129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1111396820987594129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1235202893701330349817881723635268641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (764314116670000000 : Int) * (764314116670000000 : Int) * (1235202893701330349817881723635268641 : Int) = (584176068941042371888900000000000000 : Int) * 1111396820987594129 * 1111396820987594129 := rfl
  have hBridge14 : (q11EdgeS004G012082Y * q11EdgeS004G012082Y) = N3.frac (584176068941042371888900000000000000) (1235202893701330349817881723635268641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G012082Y ^ 2) = (q11EdgeS004G012082Y * q11EdgeS004G012082Y) := pow_two q11EdgeS004G012082Y
  have hBridge16 : (q11EdgeS004G012082Y ^ 2) = N3.frac (584176068941042371888900000000000000) (1235202893701330349817881723635268641) := hBridge15.trans hBridge14
  have hInt17 : (1930004521408328671590440193180107251562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1235202893701330349817881723635268641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1930004521408328671590440193180107251562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((4489340901652095415232456541106295478422001 : Int) * 1235202893701330349817881723635268641 + (584176068941042371888900000000000000 : Int) * 1930004521408328671590440193180107251562500) * (1930004521408328671590440193180107251562500 : Int) = (5402116009372474121308862791106295478422001 : Int) * 1930004521408328671590440193180107251562500 * 1235202893701330349817881723635268641 := rfl
  have hBridge21 : ((q11EdgeS004G012082P03U ^ 2) + (q11EdgeS004G012082Y ^ 2)) = N3.frac (5402116009372474121308862791106295478422001) (1930004521408328671590440193180107251562500) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G012082P03LogArgument = N3.frac (5402116009372474121308862791106295478422001) (1930004521408328671590440193180107251562500) := rfl
  have hInt23 : (1930004521408328671590440193180107251562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1930004521408328671590440193180107251562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5402116009372474121308862791106295478422001 : Int) * 1930004521408328671590440193180107251562500 = (5402116009372474121308862791106295478422001 : Int) * 1930004521408328671590440193180107251562500 := rfl
  have hBridge26 : ((q11EdgeS004G012082P03U ^ 2) + (q11EdgeS004G012082Y ^ 2)) = q11EdgeS004G012082P03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G012082P03AtanArgument_exact : q11EdgeS004G012082P03U / q11EdgeS004G012082Y = q11EdgeS004G012082P03AtanArgument := by
  have hBridge1 : q11EdgeS004G012082P03U = N3.frac (2118806480463021288999) (1389246026234492661250) := rfl
  have hBridge2 : q11EdgeS004G012082Y = N3.frac (764314116670000000) (1111396820987594129) := rfl
  have hInt3 : (1389246026234492661250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1111396820987594129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (955392645837500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (764314116670000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2118806480463021288999 : Int) * 1111396820987594129 * (955392645837500000000 : Int) = (2118806480463021288999 : Int) * 1389246026234492661250 * (764314116670000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G012082P03U / q11EdgeS004G012082Y) = N3.frac (2118806480463021288999) (955392645837500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G012082P03AtanArgument = N3.frac (2118806480463021288999) (955392645837500000000) := rfl
  have hInt10 : (955392645837500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (955392645837500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2118806480463021288999 : Int) * 955392645837500000000 = (2118806480463021288999 : Int) * 955392645837500000000 := rfl
  have hBridge13 : (q11EdgeS004G012082P03U / q11EdgeS004G012082Y) = q11EdgeS004G012082P03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G012082P03LogK : Int := 2
def q11EdgeS004G012082P03LogDown : Rat := ((769388011921 : Rat) / 1099511627776)
def q11EdgeS004G012082P03LogUp : Rat := ((384694005961 : Rat) / 549755813888)
def q11EdgeS004G012082P03LogY : Rat := ((-330123615855 : Rat) / 1868899639697)
theorem q11EdgeS004G012082P03LogK_exact : logRed q11EdgeS004G012082P03LogArgument = q11EdgeS004G012082P03LogK := by
  have hBridge1 : q11EdgeS004G012082P03LogArgument = N3.frac (5402116009372474121308862791106295478422001) (1930004521408328671590440193180107251562500) := rfl
  have hInt2 : (1930004521408328671590440193180107251562500 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (37291138095498716475135395663928880578001 : Int) * 5402116009372474121308862791106295478422001 + (-104378539987260796902797240331652971389616 : Int) * 1930004521408328671590440193180107251562500 = 1 := rfl
  have hBridge4 : q11EdgeS004G012082P03LogArgument.num = (5402116009372474121308862791106295478422001 : Int) ∧ q11EdgeS004G012082P03LogArgument.den = (1930004521408328671590440193180107251562500 : Nat) := N3.canonical hInt2 (37291138095498716475135395663928880578001) (-104378539987260796902797240331652971389616) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 141 ≤ 5402116009372474121308862791106295478422001 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (5402116009372474121308862791106295478422001 : Nat) < 2 ^ (141 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 5402116009372474121308862791106295478422001 = 141 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1930004521408328671590440193180107251562500 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1930004521408328671590440193180107251562500 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1930004521408328671590440193180107251562500 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (1930004521408328671590440193180107251562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3860009042816657343180880386360214503125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5402116009372474121308862791106295478422001 : Int) * 1 * (3860009042816657343180880386360214503125000 : Int) = (5402116009372474121308862791106295478422001 : Int) * 1930004521408328671590440193180107251562500 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS004G012082P03LogArgument / pow2z (1 : Int)) = N3.frac (5402116009372474121308862791106295478422001) (3860009042816657343180880386360214503125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (3860009042816657343180880386360214503125000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3860009042816657343180880386360214503124999 rfl
  have hInt41 : (4 : Int) * 3860009042816657343180880386360214503125000 < (5402116009372474121308862791106295478422001 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 766311856850792991203066827878028422766002 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS004G012082P03LogArgument / pow2z (1 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (141 : Int) - 140 = 1 := rfl
  have he : (Nat.log2 q11EdgeS004G012082P03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G012082P03LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 5402116009372474121308862791106295478422001 : Int) - (Nat.log2 1930004521408328671590440193180107251562500 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS004G012082P03LogArgument (1) he hBridge42
theorem q11EdgeS004G012082P03LogDown_exact : rdn (q11EdgeS004G012082P03LogArgument / pow2z q11EdgeS004G012082P03LogK) = q11EdgeS004G012082P03LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G012082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G012082P03LogK]
  have hBridge8 : pow2z q11EdgeS004G012082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G012082P03LogArgument = N3.frac (5402116009372474121308862791106295478422001) (1930004521408328671590440193180107251562500) := rfl
  have hInt10 : (1930004521408328671590440193180107251562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (7720018085633314686361760772720429006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5402116009372474121308862791106295478422001 : Int) * 1 * (7720018085633314686361760772720429006250000 : Int) = (5402116009372474121308862791106295478422001 : Int) * 1930004521408328671590440193180107251562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G012082P03LogArgument / pow2z q11EdgeS004G012082P03LogK) = N3.frac (5402116009372474121308862791106295478422001) (7720018085633314686361760772720429006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (7720018085633314686361760772720429006250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (769388011921 : Int) * 7720018085633314686361760772720429006250000 ≤ (5402116009372474121308862791106295478422001 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 337974663496241584345993460093819854849776 rfl
  have hInt18 : (5402116009372474121308862791106295478422001 : Int) * 1099511627776 < ((769388011921 : Int)+1) * 7720018085633314686361760772720429006250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7382043422137073102015767312626609151400223 rfl
  have hBridge19 : (rdn (q11EdgeS004G012082P03LogArgument / pow2z q11EdgeS004G012082P03LogK)) = N3.frac (769388011921) 1099511627776 := root129_rdn_cert (769388011921 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G012082P03LogDown = N3.frac (769388011921) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (769388011921 : Int) * 1099511627776 = (769388011921 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G012082P03LogArgument / pow2z q11EdgeS004G012082P03LogK)) = q11EdgeS004G012082P03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G012082P03LogUp_exact : rup (q11EdgeS004G012082P03LogArgument / pow2z q11EdgeS004G012082P03LogK) = q11EdgeS004G012082P03LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G012082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G012082P03LogK]
  have hBridge8 : pow2z q11EdgeS004G012082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G012082P03LogArgument = N3.frac (5402116009372474121308862791106295478422001) (1930004521408328671590440193180107251562500) := rfl
  have hInt10 : (1930004521408328671590440193180107251562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (7720018085633314686361760772720429006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5402116009372474121308862791106295478422001 : Int) * 1 * (7720018085633314686361760772720429006250000 : Int) = (5402116009372474121308862791106295478422001 : Int) * 1930004521408328671590440193180107251562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G012082P03LogArgument / pow2z q11EdgeS004G012082P03LogK) = N3.frac (5402116009372474121308862791106295478422001) (7720018085633314686361760772720429006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (7720018085633314686361760772720429006250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((769388011922 : Int)-1) * 7720018085633314686361760772720429006250000 < (5402116009372474121308862791106295478422001 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 337974663496241584345993460093819854849775 rfl
  have hInt18 : (5402116009372474121308862791106295478422001 : Int) * 1099511627776 ≤ (769388011922 : Int) * 7720018085633314686361760772720429006250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7382043422137073102015767312626609151400224 rfl
  have hBridge19 : (rup (q11EdgeS004G012082P03LogArgument / pow2z q11EdgeS004G012082P03LogK)) = N3.frac (769388011922) 1099511627776 := root129_rup_cert (769388011922 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G012082P03LogUp = N3.frac (384694005961) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (769388011922 : Int) * 549755813888 = (384694005961 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G012082P03LogArgument / pow2z q11EdgeS004G012082P03LogK)) = q11EdgeS004G012082P03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G012082P03LogY_exact : logCoordinate q11EdgeS004G012082P03LogDown = q11EdgeS004G012082P03LogY := by
  have hBridge1 : q11EdgeS004G012082P03LogDown = N3.frac (769388011921) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((769388011921 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-330123615855 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G012082P03LogDown - (1 : Rat)) = N3.frac (-330123615855) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((769388011921 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1868899639697 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G012082P03LogDown + (1 : Rat)) = N3.frac (1868899639697) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1868899639697 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1868899639697 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-330123615855 : Int) * 1099511627776 * (1868899639697 : Int) = (-330123615855 : Int) * 1099511627776 * (1868899639697 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G012082P03LogDown - (1 : Rat)) / (q11EdgeS004G012082P03LogDown + (1 : Rat))) = N3.frac (-330123615855) (1868899639697) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G012082P03LogDown = ((q11EdgeS004G012082P03LogDown - (1 : Rat)) / (q11EdgeS004G012082P03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G012082P03LogDown = N3.frac (-330123615855) (1868899639697) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G012082P03LogY = N3.frac (-330123615855) (1868899639697) := rfl
  have hInt23 : (1868899639697 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1868899639697 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-330123615855 : Int) * 1868899639697 = (-330123615855 : Int) * 1868899639697 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G012082P03LogDown = q11EdgeS004G012082P03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G012082P03LogH0 : Rat := ((3677367637565954033450474071863875809005679930987962528872832827506511466278097745128901917571857143543409948908535936794068 : Rat) / 3638797125932640234927125559121094453751154431824593736051308310550538469125120701331078100629948550706543583640088029706343)
def q11EdgeS004G012082P03LogH1 : Rat := ((1061752929365983204169013860104732775440509843500300529106448299349004585475277384559177736829286247 : Rat) / 3125411005761001532758766756222289769847636893948659644126177106752641931900518336528671928926802581)
def q11EdgeS004G012082P03LogH2 : Rat := ((305086064368124319924858085742411490578548038730897542357344514832258954528 : Rat) / 1491364929561924131011606452737180644660176113072709722517511592743413384515)
def q11EdgeS004G012082P03LogH3 : Rat := ((12503171813660455230294907658246308863696829747781 : Rat) / 85396871606101611200004970509653404563806122407367)
def q11EdgeS004G012082P03LogH4 : Rat := ((3581952628323814278836284 : Rat) / 31435072769336187764266281)
def q11EdgeS004G012082P03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G012082P03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G012082P03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G012082P03LogP1 : Rat := ((108981601745179607381025 : Rat) / 3492785863259576418251809)
def q11EdgeS004G012082P03LogP2 : Rat := ((11876989518944934845163690298588568659530050625 : Rat) / 12199553086585944457143567215664772080543731772481)
def q11EdgeS004G012082P03LogP3 : Rat := ((1294373341685329216862561609824028639564446169144379927925041914390625 : Rat) / 42610426558912118028903041506776589847433603230648849214786045506954668129)
def q11EdgeS004G012082P03LogP4 : Rat := ((141062880033127834827297107202673967686599824362250484583243338370503673152397677415062890625 : Rat) / 148829095512428644417084131248680465230839852092793316386960814607268663423834206501365329948895361)
def q11EdgeS004G012082P03LogP5 : Rat := ((15373258612798386036265228047604744962104251967046866595225216603129542037159256427756409762762056378295822275390625 : Rat) / 519828160847520033561017937017299207678736347403513390864472615792934067017874385904439728661421221529506226234298289958049)
def q11EdgeS004G012082P03LogP6 : Rat := ((1675402347665646017700290952937984744914245367310841086599796666736226430862052519014182229914190085290818799530269917348222391465087890625 : Rat) / 1815648451532443203930433502153309051677057857981121900154405828911155673077938263133708262752896042349485303469954316777268622433955147784528360641)
theorem q11EdgeS004G012082P03LogH6_exact : hsum (q11EdgeS004G012082P03LogY ^ 2) 6 0 = q11EdgeS004G012082P03LogH6 := by
  have hBridge1 : q11EdgeS004G012082P03LogY = N3.frac (-330123615855) (1868899639697) := rfl
  have hInt2 : (1868899639697 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1868899639697 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3492785863259576418251809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-330123615855 : Int) * (-330123615855 : Int) * (3492785863259576418251809 : Int) = (108981601745179607381025 : Int) * 1868899639697 * 1868899639697 := rfl
  have hBridge6 : (q11EdgeS004G012082P03LogY * q11EdgeS004G012082P03LogY) = N3.frac (108981601745179607381025) (3492785863259576418251809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G012082P03LogY ^ 2) = (q11EdgeS004G012082P03LogY * q11EdgeS004G012082P03LogY) := pow_two q11EdgeS004G012082P03LogY
  have hBridge8 : (q11EdgeS004G012082P03LogY ^ 2) = N3.frac (108981601745179607381025) (3492785863259576418251809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G012082P03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G012082P03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G012082P03LogH5_exact : hsum (q11EdgeS004G012082P03LogY ^ 2) 5 1 = q11EdgeS004G012082P03LogH5 := by
  have hBridge1 : q11EdgeS004G012082P03LogY = N3.frac (-330123615855) (1868899639697) := rfl
  have hInt2 : (1868899639697 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1868899639697 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3492785863259576418251809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-330123615855 : Int) * (-330123615855 : Int) * (3492785863259576418251809 : Int) = (108981601745179607381025 : Int) * 1868899639697 * 1868899639697 := rfl
  have hBridge6 : (q11EdgeS004G012082P03LogY * q11EdgeS004G012082P03LogY) = N3.frac (108981601745179607381025) (3492785863259576418251809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G012082P03LogY ^ 2) = (q11EdgeS004G012082P03LogY * q11EdgeS004G012082P03LogY) := pow_two q11EdgeS004G012082P03LogY
  have hBridge8 : (q11EdgeS004G012082P03LogY ^ 2) = N3.frac (108981601745179607381025) (3492785863259576418251809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G012082P03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G012082P03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3492785863259576418251809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (108981601745179607381025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3492785863259576418251809 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G012082P03LogY ^ 2) * q11EdgeS004G012082P03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G012082P03LogY ^ 2) * q11EdgeS004G012082P03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G012082P03LogY ^ 2) * q11EdgeS004G012082P03LogH6)) = q11EdgeS004G012082P03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G012082P03LogY ^ 2) 5 0 q11EdgeS004G012082P03LogH6 q11EdgeS004G012082P03LogH5 q11EdgeS004G012082P03LogH6_exact hBridge32
theorem q11EdgeS004G012082P03LogH4_exact : hsum (q11EdgeS004G012082P03LogY ^ 2) 4 2 = q11EdgeS004G012082P03LogH4 := by
  have hBridge1 : q11EdgeS004G012082P03LogY = N3.frac (-330123615855) (1868899639697) := rfl
  have hInt2 : (1868899639697 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1868899639697 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3492785863259576418251809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-330123615855 : Int) * (-330123615855 : Int) * (3492785863259576418251809 : Int) = (108981601745179607381025 : Int) * 1868899639697 * 1868899639697 := rfl
  have hBridge6 : (q11EdgeS004G012082P03LogY * q11EdgeS004G012082P03LogY) = N3.frac (108981601745179607381025) (3492785863259576418251809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G012082P03LogY ^ 2) = (q11EdgeS004G012082P03LogY * q11EdgeS004G012082P03LogY) := pow_two q11EdgeS004G012082P03LogY
  have hBridge8 : (q11EdgeS004G012082P03LogY ^ 2) = N3.frac (108981601745179607381025) (3492785863259576418251809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G012082P03LogH4 = N3.frac (3581952628323814278836284) (31435072769336187764266281) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G012082P03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3492785863259576418251809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3492785863259576418251809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (108981601745179607381025 : Int) * (1 : Int) * (3492785863259576418251809 : Int) = (9907418340470873398275 : Int) * 3492785863259576418251809 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G012082P03LogY ^ 2) * q11EdgeS004G012082P03LogH5) = N3.frac (9907418340470873398275) (3492785863259576418251809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3492785863259576418251809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (31435072769336187764266281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3492785863259576418251809 + (9907418340470873398275 : Int) * 9) * (31435072769336187764266281 : Int) = (3581952628323814278836284 : Int) * 9 * 3492785863259576418251809 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G012082P03LogY ^ 2) * q11EdgeS004G012082P03LogH5)) = N3.frac (3581952628323814278836284) (31435072769336187764266281) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (31435072769336187764266281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (31435072769336187764266281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3581952628323814278836284 : Int) * 31435072769336187764266281 = (3581952628323814278836284 : Int) * 31435072769336187764266281 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G012082P03LogY ^ 2) * q11EdgeS004G012082P03LogH5)) = q11EdgeS004G012082P03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G012082P03LogY ^ 2) 4 1 q11EdgeS004G012082P03LogH5 q11EdgeS004G012082P03LogH4 q11EdgeS004G012082P03LogH5_exact hBridge32
theorem q11EdgeS004G012082P03LogH3_exact : hsum (q11EdgeS004G012082P03LogY ^ 2) 3 3 = q11EdgeS004G012082P03LogH3 := by
  have hBridge1 : q11EdgeS004G012082P03LogY = N3.frac (-330123615855) (1868899639697) := rfl
  have hInt2 : (1868899639697 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1868899639697 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3492785863259576418251809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-330123615855 : Int) * (-330123615855 : Int) * (3492785863259576418251809 : Int) = (108981601745179607381025 : Int) * 1868899639697 * 1868899639697 := rfl
  have hBridge6 : (q11EdgeS004G012082P03LogY * q11EdgeS004G012082P03LogY) = N3.frac (108981601745179607381025) (3492785863259576418251809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G012082P03LogY ^ 2) = (q11EdgeS004G012082P03LogY * q11EdgeS004G012082P03LogY) := pow_two q11EdgeS004G012082P03LogY
  have hBridge8 : (q11EdgeS004G012082P03LogY ^ 2) = N3.frac (108981601745179607381025) (3492785863259576418251809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G012082P03LogH3 = N3.frac (12503171813660455230294907658246308863696829747781) (85396871606101611200004970509653404563806122407367) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G012082P03LogH4 = N3.frac (3581952628323814278836284) (31435072769336187764266281) := rfl
  have hInt19 : (3492785863259576418251809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (31435072769336187764266281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (12199553086585944457143567215664772080543731772481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (108981601745179607381025 : Int) * (3581952628323814278836284 : Int) * (12199553086585944457143567215664772080543731772481 : Int) = (43374103867787253307334348940219540450442567900 : Int) * 3492785863259576418251809 * 31435072769336187764266281 := rfl
  have hBridge23 : ((q11EdgeS004G012082P03LogY ^ 2) * q11EdgeS004G012082P03LogH4) = N3.frac (43374103867787253307334348940219540450442567900) (12199553086585944457143567215664772080543731772481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (12199553086585944457143567215664772080543731772481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (85396871606101611200004970509653404563806122407367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 12199553086585944457143567215664772080543731772481 + (43374103867787253307334348940219540450442567900 : Int) * 7) * (85396871606101611200004970509653404563806122407367 : Int) = (12503171813660455230294907658246308863696829747781 : Int) * 7 * 12199553086585944457143567215664772080543731772481 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G012082P03LogY ^ 2) * q11EdgeS004G012082P03LogH4)) = N3.frac (12503171813660455230294907658246308863696829747781) (85396871606101611200004970509653404563806122407367) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (85396871606101611200004970509653404563806122407367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (85396871606101611200004970509653404563806122407367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (12503171813660455230294907658246308863696829747781 : Int) * 85396871606101611200004970509653404563806122407367 = (12503171813660455230294907658246308863696829747781 : Int) * 85396871606101611200004970509653404563806122407367 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G012082P03LogY ^ 2) * q11EdgeS004G012082P03LogH4)) = q11EdgeS004G012082P03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G012082P03LogY ^ 2) 3 2 q11EdgeS004G012082P03LogH4 q11EdgeS004G012082P03LogH3 q11EdgeS004G012082P03LogH4_exact hBridge32
theorem q11EdgeS004G012082P03LogH2_exact : hsum (q11EdgeS004G012082P03LogY ^ 2) 2 4 = q11EdgeS004G012082P03LogH2 := by
  have hBridge1 : q11EdgeS004G012082P03LogY = N3.frac (-330123615855) (1868899639697) := rfl
  have hInt2 : (1868899639697 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1868899639697 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3492785863259576418251809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-330123615855 : Int) * (-330123615855 : Int) * (3492785863259576418251809 : Int) = (108981601745179607381025 : Int) * 1868899639697 * 1868899639697 := rfl
  have hBridge6 : (q11EdgeS004G012082P03LogY * q11EdgeS004G012082P03LogY) = N3.frac (108981601745179607381025) (3492785863259576418251809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G012082P03LogY ^ 2) = (q11EdgeS004G012082P03LogY * q11EdgeS004G012082P03LogY) := pow_two q11EdgeS004G012082P03LogY
  have hBridge8 : (q11EdgeS004G012082P03LogY ^ 2) = N3.frac (108981601745179607381025) (3492785863259576418251809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G012082P03LogH2 = N3.frac (305086064368124319924858085742411490578548038730897542357344514832258954528) (1491364929561924131011606452737180644660176113072709722517511592743413384515) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G012082P03LogH3 = N3.frac (12503171813660455230294907658246308863696829747781) (85396871606101611200004970509653404563806122407367) := rfl
  have hInt19 : (3492785863259576418251809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (85396871606101611200004970509653404563806122407367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (298272985912384826202321290547436128932035222614541944503502318548682676903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (108981601745179607381025 : Int) * (12503171813660455230294907658246308863696829747781 : Int) * (298272985912384826202321290547436128932035222614541944503502318548682676903 : Int) = (1362615691147898744507359038995072329302563223271119570768439256715255525 : Int) * 3492785863259576418251809 * 85396871606101611200004970509653404563806122407367 := rfl
  have hBridge23 : ((q11EdgeS004G012082P03LogY ^ 2) * q11EdgeS004G012082P03LogH3) = N3.frac (1362615691147898744507359038995072329302563223271119570768439256715255525) (298272985912384826202321290547436128932035222614541944503502318548682676903) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (298272985912384826202321290547436128932035222614541944503502318548682676903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1491364929561924131011606452737180644660176113072709722517511592743413384515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 298272985912384826202321290547436128932035222614541944503502318548682676903 + (1362615691147898744507359038995072329302563223271119570768439256715255525 : Int) * 5) * (1491364929561924131011606452737180644660176113072709722517511592743413384515 : Int) = (305086064368124319924858085742411490578548038730897542357344514832258954528 : Int) * 5 * 298272985912384826202321290547436128932035222614541944503502318548682676903 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G012082P03LogY ^ 2) * q11EdgeS004G012082P03LogH3)) = N3.frac (305086064368124319924858085742411490578548038730897542357344514832258954528) (1491364929561924131011606452737180644660176113072709722517511592743413384515) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1491364929561924131011606452737180644660176113072709722517511592743413384515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1491364929561924131011606452737180644660176113072709722517511592743413384515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (305086064368124319924858085742411490578548038730897542357344514832258954528 : Int) * 1491364929561924131011606452737180644660176113072709722517511592743413384515 = (305086064368124319924858085742411490578548038730897542357344514832258954528 : Int) * 1491364929561924131011606452737180644660176113072709722517511592743413384515 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G012082P03LogY ^ 2) * q11EdgeS004G012082P03LogH3)) = q11EdgeS004G012082P03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G012082P03LogY ^ 2) 2 3 q11EdgeS004G012082P03LogH3 q11EdgeS004G012082P03LogH2 q11EdgeS004G012082P03LogH3_exact hBridge32
theorem q11EdgeS004G012082P03LogH1_exact : hsum (q11EdgeS004G012082P03LogY ^ 2) 1 5 = q11EdgeS004G012082P03LogH1 := by
  have hBridge1 : q11EdgeS004G012082P03LogY = N3.frac (-330123615855) (1868899639697) := rfl
  have hInt2 : (1868899639697 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1868899639697 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3492785863259576418251809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-330123615855 : Int) * (-330123615855 : Int) * (3492785863259576418251809 : Int) = (108981601745179607381025 : Int) * 1868899639697 * 1868899639697 := rfl
  have hBridge6 : (q11EdgeS004G012082P03LogY * q11EdgeS004G012082P03LogY) = N3.frac (108981601745179607381025) (3492785863259576418251809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G012082P03LogY ^ 2) = (q11EdgeS004G012082P03LogY * q11EdgeS004G012082P03LogY) := pow_two q11EdgeS004G012082P03LogY
  have hBridge8 : (q11EdgeS004G012082P03LogY ^ 2) = N3.frac (108981601745179607381025) (3492785863259576418251809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G012082P03LogH1 = N3.frac (1061752929365983204169013860104732775440509843500300529106448299349004585475277384559177736829286247) (3125411005761001532758766756222289769847636893948659644126177106752641931900518336528671928926802581) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G012082P03LogH2 = N3.frac (305086064368124319924858085742411490578548038730897542357344514832258954528) (1491364929561924131011606452737180644660176113072709722517511592743413384515) := rfl
  have hInt19 : (3492785863259576418251809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1491364929561924131011606452737180644660176113072709722517511592743413384515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1041803668587000510919588918740763256615878964649553214708725702250880643966839445509557309642267527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (108981601745179607381025 : Int) * (305086064368124319924858085742411490578548038730897542357344514832258954528 : Int) * (1041803668587000510919588918740763256615878964649553214708725702250880643966839445509557309642267527 : Int) = (6649753592994231083141647121323172941543626283582438132574199032707980502812646349873475729006240 : Int) * 3492785863259576418251809 * 1491364929561924131011606452737180644660176113072709722517511592743413384515 := rfl
  have hBridge23 : ((q11EdgeS004G012082P03LogY ^ 2) * q11EdgeS004G012082P03LogH2) = N3.frac (6649753592994231083141647121323172941543626283582438132574199032707980502812646349873475729006240) (1041803668587000510919588918740763256615878964649553214708725702250880643966839445509557309642267527) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1041803668587000510919588918740763256615878964649553214708725702250880643966839445509557309642267527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3125411005761001532758766756222289769847636893948659644126177106752641931900518336528671928926802581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1041803668587000510919588918740763256615878964649553214708725702250880643966839445509557309642267527 + (6649753592994231083141647121323172941543626283582438132574199032707980502812646349873475729006240 : Int) * 3) * (3125411005761001532758766756222289769847636893948659644126177106752641931900518336528671928926802581 : Int) = (1061752929365983204169013860104732775440509843500300529106448299349004585475277384559177736829286247 : Int) * 3 * 1041803668587000510919588918740763256615878964649553214708725702250880643966839445509557309642267527 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G012082P03LogY ^ 2) * q11EdgeS004G012082P03LogH2)) = N3.frac (1061752929365983204169013860104732775440509843500300529106448299349004585475277384559177736829286247) (3125411005761001532758766756222289769847636893948659644126177106752641931900518336528671928926802581) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3125411005761001532758766756222289769847636893948659644126177106752641931900518336528671928926802581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3125411005761001532758766756222289769847636893948659644126177106752641931900518336528671928926802581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1061752929365983204169013860104732775440509843500300529106448299349004585475277384559177736829286247 : Int) * 3125411005761001532758766756222289769847636893948659644126177106752641931900518336528671928926802581 = (1061752929365983204169013860104732775440509843500300529106448299349004585475277384559177736829286247 : Int) * 3125411005761001532758766756222289769847636893948659644126177106752641931900518336528671928926802581 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G012082P03LogY ^ 2) * q11EdgeS004G012082P03LogH2)) = q11EdgeS004G012082P03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G012082P03LogY ^ 2) 1 4 q11EdgeS004G012082P03LogH2 q11EdgeS004G012082P03LogH1 q11EdgeS004G012082P03LogH2_exact hBridge32
theorem q11EdgeS004G012082P03LogH0_exact : hsum (q11EdgeS004G012082P03LogY ^ 2) 0 6 = q11EdgeS004G012082P03LogH0 := by
  have hBridge1 : q11EdgeS004G012082P03LogY = N3.frac (-330123615855) (1868899639697) := rfl
  have hInt2 : (1868899639697 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1868899639697 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3492785863259576418251809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-330123615855 : Int) * (-330123615855 : Int) * (3492785863259576418251809 : Int) = (108981601745179607381025 : Int) * 1868899639697 * 1868899639697 := rfl
  have hBridge6 : (q11EdgeS004G012082P03LogY * q11EdgeS004G012082P03LogY) = N3.frac (108981601745179607381025) (3492785863259576418251809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G012082P03LogY ^ 2) = (q11EdgeS004G012082P03LogY * q11EdgeS004G012082P03LogY) := pow_two q11EdgeS004G012082P03LogY
  have hBridge8 : (q11EdgeS004G012082P03LogY ^ 2) = N3.frac (108981601745179607381025) (3492785863259576418251809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G012082P03LogH0 = N3.frac (3677367637565954033450474071863875809005679930987962528872832827506511466278097745128901917571857143543409948908535936794068) (3638797125932640234927125559121094453751154431824593736051308310550538469125120701331078100629948550706543583640088029706343) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G012082P03LogH1 = N3.frac (1061752929365983204169013860104732775440509843500300529106448299349004585475277384559177736829286247) (3125411005761001532758766756222289769847636893948659644126177106752641931900518336528671928926802581) := rfl
  have hInt19 : (3492785863259576418251809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3125411005761001532758766756222289769847636893948659644126177106752641931900518336528671928926802581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3638797125932640234927125559121094453751154431824593736051308310550538469125120701331078100629948550706543583640088029706343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (108981601745179607381025 : Int) * (1061752929365983204169013860104732775440509843500300529106448299349004585475277384559177736829286247 : Int) * (3638797125932640234927125559121094453751154431824593736051308310550538469125120701331078100629948550706543583640088029706343 : Int) = (38570511633313798523348512742781355254525499163368792821524516955972997152977043797823816941908592836866365268447907087725 : Int) * 3492785863259576418251809 * 3125411005761001532758766756222289769847636893948659644126177106752641931900518336528671928926802581 := rfl
  have hBridge23 : ((q11EdgeS004G012082P03LogY ^ 2) * q11EdgeS004G012082P03LogH1) = N3.frac (38570511633313798523348512742781355254525499163368792821524516955972997152977043797823816941908592836866365268447907087725) (3638797125932640234927125559121094453751154431824593736051308310550538469125120701331078100629948550706543583640088029706343) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3638797125932640234927125559121094453751154431824593736051308310550538469125120701331078100629948550706543583640088029706343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3638797125932640234927125559121094453751154431824593736051308310550538469125120701331078100629948550706543583640088029706343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3638797125932640234927125559121094453751154431824593736051308310550538469125120701331078100629948550706543583640088029706343 + (38570511633313798523348512742781355254525499163368792821524516955972997152977043797823816941908592836866365268447907087725 : Int) * 1) * (3638797125932640234927125559121094453751154431824593736051308310550538469125120701331078100629948550706543583640088029706343 : Int) = (3677367637565954033450474071863875809005679930987962528872832827506511466278097745128901917571857143543409948908535936794068 : Int) * 1 * 3638797125932640234927125559121094453751154431824593736051308310550538469125120701331078100629948550706543583640088029706343 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G012082P03LogY ^ 2) * q11EdgeS004G012082P03LogH1)) = N3.frac (3677367637565954033450474071863875809005679930987962528872832827506511466278097745128901917571857143543409948908535936794068) (3638797125932640234927125559121094453751154431824593736051308310550538469125120701331078100629948550706543583640088029706343) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3638797125932640234927125559121094453751154431824593736051308310550538469125120701331078100629948550706543583640088029706343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3638797125932640234927125559121094453751154431824593736051308310550538469125120701331078100629948550706543583640088029706343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3677367637565954033450474071863875809005679930987962528872832827506511466278097745128901917571857143543409948908535936794068 : Int) * 3638797125932640234927125559121094453751154431824593736051308310550538469125120701331078100629948550706543583640088029706343 = (3677367637565954033450474071863875809005679930987962528872832827506511466278097745128901917571857143543409948908535936794068 : Int) * 3638797125932640234927125559121094453751154431824593736051308310550538469125120701331078100629948550706543583640088029706343 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G012082P03LogY ^ 2) * q11EdgeS004G012082P03LogH1)) = q11EdgeS004G012082P03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G012082P03LogY ^ 2) 0 5 q11EdgeS004G012082P03LogH1 q11EdgeS004G012082P03LogH0 q11EdgeS004G012082P03LogH1_exact hBridge32
theorem q11EdgeS004G012082P03LogP0_exact : (q11EdgeS004G012082P03LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G012082P03LogP0 := by
  have hBridge1 : q11EdgeS004G012082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G012082P03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G012082P03LogP1_exact : (q11EdgeS004G012082P03LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G012082P03LogP1 := by
  have hBridge1 : q11EdgeS004G012082P03LogP1 = N3.frac (108981601745179607381025) (3492785863259576418251809) := rfl
  have hBridge2 : q11EdgeS004G012082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G012082P03LogY = N3.frac (-330123615855) (1868899639697) := rfl
  have hInt4 : (1868899639697 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1868899639697 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3492785863259576418251809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-330123615855 : Int) * (-330123615855 : Int) * (3492785863259576418251809 : Int) = (108981601745179607381025 : Int) * 1868899639697 * 1868899639697 := rfl
  have hBridge8 : (q11EdgeS004G012082P03LogY * q11EdgeS004G012082P03LogY) = N3.frac (108981601745179607381025) (3492785863259576418251809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G012082P03LogY ^ 2) = (q11EdgeS004G012082P03LogY * q11EdgeS004G012082P03LogY) := pow_two q11EdgeS004G012082P03LogY
  have hBridge10 : (q11EdgeS004G012082P03LogY ^ 2) = N3.frac (108981601745179607381025) (3492785863259576418251809) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3492785863259576418251809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3492785863259576418251809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (108981601745179607381025 : Int) * (3492785863259576418251809 : Int) = (108981601745179607381025 : Int) * 1 * 3492785863259576418251809 := rfl
  have hBridge15 : (q11EdgeS004G012082P03LogP0 * (q11EdgeS004G012082P03LogY ^ 2)) = N3.frac (108981601745179607381025) (3492785863259576418251809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3492785863259576418251809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3492785863259576418251809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (108981601745179607381025 : Int) * 3492785863259576418251809 = (108981601745179607381025 : Int) * 3492785863259576418251809 := rfl
  have hBridge19 : (q11EdgeS004G012082P03LogP0 * (q11EdgeS004G012082P03LogY ^ 2)) = q11EdgeS004G012082P03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G012082P03LogY ^ 2) 0 q11EdgeS004G012082P03LogP0 q11EdgeS004G012082P03LogP1 q11EdgeS004G012082P03LogP0_exact hBridge19
theorem q11EdgeS004G012082P03LogP2_exact : (q11EdgeS004G012082P03LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G012082P03LogP2 := by
  have hBridge1 : q11EdgeS004G012082P03LogP2 = N3.frac (11876989518944934845163690298588568659530050625) (12199553086585944457143567215664772080543731772481) := rfl
  have hBridge2 : q11EdgeS004G012082P03LogP1 = N3.frac (108981601745179607381025) (3492785863259576418251809) := rfl
  have hBridge3 : q11EdgeS004G012082P03LogY = N3.frac (-330123615855) (1868899639697) := rfl
  have hInt4 : (1868899639697 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1868899639697 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3492785863259576418251809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-330123615855 : Int) * (-330123615855 : Int) * (3492785863259576418251809 : Int) = (108981601745179607381025 : Int) * 1868899639697 * 1868899639697 := rfl
  have hBridge8 : (q11EdgeS004G012082P03LogY * q11EdgeS004G012082P03LogY) = N3.frac (108981601745179607381025) (3492785863259576418251809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G012082P03LogY ^ 2) = (q11EdgeS004G012082P03LogY * q11EdgeS004G012082P03LogY) := pow_two q11EdgeS004G012082P03LogY
  have hBridge10 : (q11EdgeS004G012082P03LogY ^ 2) = N3.frac (108981601745179607381025) (3492785863259576418251809) := hBridge9.trans hBridge8
  have hInt11 : (3492785863259576418251809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3492785863259576418251809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (12199553086585944457143567215664772080543731772481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (108981601745179607381025 : Int) * (108981601745179607381025 : Int) * (12199553086585944457143567215664772080543731772481 : Int) = (11876989518944934845163690298588568659530050625 : Int) * 3492785863259576418251809 * 3492785863259576418251809 := rfl
  have hBridge15 : (q11EdgeS004G012082P03LogP1 * (q11EdgeS004G012082P03LogY ^ 2)) = N3.frac (11876989518944934845163690298588568659530050625) (12199553086585944457143567215664772080543731772481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (12199553086585944457143567215664772080543731772481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (12199553086585944457143567215664772080543731772481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (11876989518944934845163690298588568659530050625 : Int) * 12199553086585944457143567215664772080543731772481 = (11876989518944934845163690298588568659530050625 : Int) * 12199553086585944457143567215664772080543731772481 := rfl
  have hBridge19 : (q11EdgeS004G012082P03LogP1 * (q11EdgeS004G012082P03LogY ^ 2)) = q11EdgeS004G012082P03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G012082P03LogY ^ 2) 1 q11EdgeS004G012082P03LogP1 q11EdgeS004G012082P03LogP2 q11EdgeS004G012082P03LogP1_exact hBridge19
theorem q11EdgeS004G012082P03LogP3_exact : (q11EdgeS004G012082P03LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G012082P03LogP3 := by
  have hBridge1 : q11EdgeS004G012082P03LogP3 = N3.frac (1294373341685329216862561609824028639564446169144379927925041914390625) (42610426558912118028903041506776589847433603230648849214786045506954668129) := rfl
  have hBridge2 : q11EdgeS004G012082P03LogP2 = N3.frac (11876989518944934845163690298588568659530050625) (12199553086585944457143567215664772080543731772481) := rfl
  have hBridge3 : q11EdgeS004G012082P03LogY = N3.frac (-330123615855) (1868899639697) := rfl
  have hInt4 : (1868899639697 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1868899639697 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3492785863259576418251809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-330123615855 : Int) * (-330123615855 : Int) * (3492785863259576418251809 : Int) = (108981601745179607381025 : Int) * 1868899639697 * 1868899639697 := rfl
  have hBridge8 : (q11EdgeS004G012082P03LogY * q11EdgeS004G012082P03LogY) = N3.frac (108981601745179607381025) (3492785863259576418251809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G012082P03LogY ^ 2) = (q11EdgeS004G012082P03LogY * q11EdgeS004G012082P03LogY) := pow_two q11EdgeS004G012082P03LogY
  have hBridge10 : (q11EdgeS004G012082P03LogY ^ 2) = N3.frac (108981601745179607381025) (3492785863259576418251809) := hBridge9.trans hBridge8
  have hInt11 : (12199553086585944457143567215664772080543731772481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3492785863259576418251809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (42610426558912118028903041506776589847433603230648849214786045506954668129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11876989518944934845163690298588568659530050625 : Int) * (108981601745179607381025 : Int) * (42610426558912118028903041506776589847433603230648849214786045506954668129 : Int) = (1294373341685329216862561609824028639564446169144379927925041914390625 : Int) * 12199553086585944457143567215664772080543731772481 * 3492785863259576418251809 := rfl
  have hBridge15 : (q11EdgeS004G012082P03LogP2 * (q11EdgeS004G012082P03LogY ^ 2)) = N3.frac (1294373341685329216862561609824028639564446169144379927925041914390625) (42610426558912118028903041506776589847433603230648849214786045506954668129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (42610426558912118028903041506776589847433603230648849214786045506954668129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (42610426558912118028903041506776589847433603230648849214786045506954668129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1294373341685329216862561609824028639564446169144379927925041914390625 : Int) * 42610426558912118028903041506776589847433603230648849214786045506954668129 = (1294373341685329216862561609824028639564446169144379927925041914390625 : Int) * 42610426558912118028903041506776589847433603230648849214786045506954668129 := rfl
  have hBridge19 : (q11EdgeS004G012082P03LogP2 * (q11EdgeS004G012082P03LogY ^ 2)) = q11EdgeS004G012082P03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G012082P03LogY ^ 2) 2 q11EdgeS004G012082P03LogP2 q11EdgeS004G012082P03LogP3 q11EdgeS004G012082P03LogP2_exact hBridge19
theorem q11EdgeS004G012082P03LogP4_exact : (q11EdgeS004G012082P03LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G012082P03LogP4 := by
  have hBridge1 : q11EdgeS004G012082P03LogP4 = N3.frac (141062880033127834827297107202673967686599824362250484583243338370503673152397677415062890625) (148829095512428644417084131248680465230839852092793316386960814607268663423834206501365329948895361) := rfl
  have hBridge2 : q11EdgeS004G012082P03LogP3 = N3.frac (1294373341685329216862561609824028639564446169144379927925041914390625) (42610426558912118028903041506776589847433603230648849214786045506954668129) := rfl
  have hBridge3 : q11EdgeS004G012082P03LogY = N3.frac (-330123615855) (1868899639697) := rfl
  have hInt4 : (1868899639697 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1868899639697 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3492785863259576418251809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-330123615855 : Int) * (-330123615855 : Int) * (3492785863259576418251809 : Int) = (108981601745179607381025 : Int) * 1868899639697 * 1868899639697 := rfl
  have hBridge8 : (q11EdgeS004G012082P03LogY * q11EdgeS004G012082P03LogY) = N3.frac (108981601745179607381025) (3492785863259576418251809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G012082P03LogY ^ 2) = (q11EdgeS004G012082P03LogY * q11EdgeS004G012082P03LogY) := pow_two q11EdgeS004G012082P03LogY
  have hBridge10 : (q11EdgeS004G012082P03LogY ^ 2) = N3.frac (108981601745179607381025) (3492785863259576418251809) := hBridge9.trans hBridge8
  have hInt11 : (42610426558912118028903041506776589847433603230648849214786045506954668129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3492785863259576418251809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (148829095512428644417084131248680465230839852092793316386960814607268663423834206501365329948895361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1294373341685329216862561609824028639564446169144379927925041914390625 : Int) * (108981601745179607381025 : Int) * (148829095512428644417084131248680465230839852092793316386960814607268663423834206501365329948895361 : Int) = (141062880033127834827297107202673967686599824362250484583243338370503673152397677415062890625 : Int) * 42610426558912118028903041506776589847433603230648849214786045506954668129 * 3492785863259576418251809 := rfl
  have hBridge15 : (q11EdgeS004G012082P03LogP3 * (q11EdgeS004G012082P03LogY ^ 2)) = N3.frac (141062880033127834827297107202673967686599824362250484583243338370503673152397677415062890625) (148829095512428644417084131248680465230839852092793316386960814607268663423834206501365329948895361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (148829095512428644417084131248680465230839852092793316386960814607268663423834206501365329948895361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (148829095512428644417084131248680465230839852092793316386960814607268663423834206501365329948895361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (141062880033127834827297107202673967686599824362250484583243338370503673152397677415062890625 : Int) * 148829095512428644417084131248680465230839852092793316386960814607268663423834206501365329948895361 = (141062880033127834827297107202673967686599824362250484583243338370503673152397677415062890625 : Int) * 148829095512428644417084131248680465230839852092793316386960814607268663423834206501365329948895361 := rfl
  have hBridge19 : (q11EdgeS004G012082P03LogP3 * (q11EdgeS004G012082P03LogY ^ 2)) = q11EdgeS004G012082P03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G012082P03LogY ^ 2) 3 q11EdgeS004G012082P03LogP3 q11EdgeS004G012082P03LogP4 q11EdgeS004G012082P03LogP3_exact hBridge19
theorem q11EdgeS004G012082P03LogP5_exact : (q11EdgeS004G012082P03LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G012082P03LogP5 := by
  have hBridge1 : q11EdgeS004G012082P03LogP5 = N3.frac (15373258612798386036265228047604744962104251967046866595225216603129542037159256427756409762762056378295822275390625) (519828160847520033561017937017299207678736347403513390864472615792934067017874385904439728661421221529506226234298289958049) := rfl
  have hBridge2 : q11EdgeS004G012082P03LogP4 = N3.frac (141062880033127834827297107202673967686599824362250484583243338370503673152397677415062890625) (148829095512428644417084131248680465230839852092793316386960814607268663423834206501365329948895361) := rfl
  have hBridge3 : q11EdgeS004G012082P03LogY = N3.frac (-330123615855) (1868899639697) := rfl
  have hInt4 : (1868899639697 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1868899639697 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3492785863259576418251809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-330123615855 : Int) * (-330123615855 : Int) * (3492785863259576418251809 : Int) = (108981601745179607381025 : Int) * 1868899639697 * 1868899639697 := rfl
  have hBridge8 : (q11EdgeS004G012082P03LogY * q11EdgeS004G012082P03LogY) = N3.frac (108981601745179607381025) (3492785863259576418251809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G012082P03LogY ^ 2) = (q11EdgeS004G012082P03LogY * q11EdgeS004G012082P03LogY) := pow_two q11EdgeS004G012082P03LogY
  have hBridge10 : (q11EdgeS004G012082P03LogY ^ 2) = N3.frac (108981601745179607381025) (3492785863259576418251809) := hBridge9.trans hBridge8
  have hInt11 : (148829095512428644417084131248680465230839852092793316386960814607268663423834206501365329948895361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3492785863259576418251809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (519828160847520033561017937017299207678736347403513390864472615792934067017874385904439728661421221529506226234298289958049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (141062880033127834827297107202673967686599824362250484583243338370503673152397677415062890625 : Int) * (108981601745179607381025 : Int) * (519828160847520033561017937017299207678736347403513390864472615792934067017874385904439728661421221529506226234298289958049 : Int) = (15373258612798386036265228047604744962104251967046866595225216603129542037159256427756409762762056378295822275390625 : Int) * 148829095512428644417084131248680465230839852092793316386960814607268663423834206501365329948895361 * 3492785863259576418251809 := rfl
  have hBridge15 : (q11EdgeS004G012082P03LogP4 * (q11EdgeS004G012082P03LogY ^ 2)) = N3.frac (15373258612798386036265228047604744962104251967046866595225216603129542037159256427756409762762056378295822275390625) (519828160847520033561017937017299207678736347403513390864472615792934067017874385904439728661421221529506226234298289958049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (519828160847520033561017937017299207678736347403513390864472615792934067017874385904439728661421221529506226234298289958049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (519828160847520033561017937017299207678736347403513390864472615792934067017874385904439728661421221529506226234298289958049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (15373258612798386036265228047604744962104251967046866595225216603129542037159256427756409762762056378295822275390625 : Int) * 519828160847520033561017937017299207678736347403513390864472615792934067017874385904439728661421221529506226234298289958049 = (15373258612798386036265228047604744962104251967046866595225216603129542037159256427756409762762056378295822275390625 : Int) * 519828160847520033561017937017299207678736347403513390864472615792934067017874385904439728661421221529506226234298289958049 := rfl
  have hBridge19 : (q11EdgeS004G012082P03LogP4 * (q11EdgeS004G012082P03LogY ^ 2)) = q11EdgeS004G012082P03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G012082P03LogY ^ 2) 4 q11EdgeS004G012082P03LogP4 q11EdgeS004G012082P03LogP5 q11EdgeS004G012082P03LogP4_exact hBridge19
theorem q11EdgeS004G012082P03LogP6_exact : (q11EdgeS004G012082P03LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G012082P03LogP6 := by
  have hBridge1 : q11EdgeS004G012082P03LogP6 = N3.frac (1675402347665646017700290952937984744914245367310841086599796666736226430862052519014182229914190085290818799530269917348222391465087890625) (1815648451532443203930433502153309051677057857981121900154405828911155673077938263133708262752896042349485303469954316777268622433955147784528360641) := rfl
  have hBridge2 : q11EdgeS004G012082P03LogP5 = N3.frac (15373258612798386036265228047604744962104251967046866595225216603129542037159256427756409762762056378295822275390625) (519828160847520033561017937017299207678736347403513390864472615792934067017874385904439728661421221529506226234298289958049) := rfl
  have hBridge3 : q11EdgeS004G012082P03LogY = N3.frac (-330123615855) (1868899639697) := rfl
  have hInt4 : (1868899639697 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1868899639697 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3492785863259576418251809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-330123615855 : Int) * (-330123615855 : Int) * (3492785863259576418251809 : Int) = (108981601745179607381025 : Int) * 1868899639697 * 1868899639697 := rfl
  have hBridge8 : (q11EdgeS004G012082P03LogY * q11EdgeS004G012082P03LogY) = N3.frac (108981601745179607381025) (3492785863259576418251809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G012082P03LogY ^ 2) = (q11EdgeS004G012082P03LogY * q11EdgeS004G012082P03LogY) := pow_two q11EdgeS004G012082P03LogY
  have hBridge10 : (q11EdgeS004G012082P03LogY ^ 2) = N3.frac (108981601745179607381025) (3492785863259576418251809) := hBridge9.trans hBridge8
  have hInt11 : (519828160847520033561017937017299207678736347403513390864472615792934067017874385904439728661421221529506226234298289958049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3492785863259576418251809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1815648451532443203930433502153309051677057857981121900154405828911155673077938263133708262752896042349485303469954316777268622433955147784528360641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (15373258612798386036265228047604744962104251967046866595225216603129542037159256427756409762762056378295822275390625 : Int) * (108981601745179607381025 : Int) * (1815648451532443203930433502153309051677057857981121900154405828911155673077938263133708262752896042349485303469954316777268622433955147784528360641 : Int) = (1675402347665646017700290952937984744914245367310841086599796666736226430862052519014182229914190085290818799530269917348222391465087890625 : Int) * 519828160847520033561017937017299207678736347403513390864472615792934067017874385904439728661421221529506226234298289958049 * 3492785863259576418251809 := rfl
  have hBridge15 : (q11EdgeS004G012082P03LogP5 * (q11EdgeS004G012082P03LogY ^ 2)) = N3.frac (1675402347665646017700290952937984744914245367310841086599796666736226430862052519014182229914190085290818799530269917348222391465087890625) (1815648451532443203930433502153309051677057857981121900154405828911155673077938263133708262752896042349485303469954316777268622433955147784528360641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1815648451532443203930433502153309051677057857981121900154405828911155673077938263133708262752896042349485303469954316777268622433955147784528360641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1815648451532443203930433502153309051677057857981121900154405828911155673077938263133708262752896042349485303469954316777268622433955147784528360641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1675402347665646017700290952937984744914245367310841086599796666736226430862052519014182229914190085290818799530269917348222391465087890625 : Int) * 1815648451532443203930433502153309051677057857981121900154405828911155673077938263133708262752896042349485303469954316777268622433955147784528360641 = (1675402347665646017700290952937984744914245367310841086599796666736226430862052519014182229914190085290818799530269917348222391465087890625 : Int) * 1815648451532443203930433502153309051677057857981121900154405828911155673077938263133708262752896042349485303469954316777268622433955147784528360641 := rfl
  have hBridge19 : (q11EdgeS004G012082P03LogP5 * (q11EdgeS004G012082P03LogY ^ 2)) = q11EdgeS004G012082P03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G012082P03LogY ^ 2) 5 q11EdgeS004G012082P03LogP5 q11EdgeS004G012082P03LogP6 q11EdgeS004G012082P03LogP5_exact hBridge19
def q11EdgeS004G012082P03LogPositive : QI := ⟨((1131692556837 : Rat) / 1099511627776), ((282923139395 : Rat) / 274877906944)⟩
theorem q11EdgeS004G012082P03LogPositive_exact : logPos q11EdgeS004G012082P03LogArgument q11EdgeS004G012082P03LogK = q11EdgeS004G012082P03LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G012082P03LogArgument q11EdgeS004G012082P03LogK q11EdgeS004G012082P03LogDown q11EdgeS004G012082P03LogUp q11EdgeS004G012082P03LogY q11EdgeS004G012082P03LogH0 q11EdgeS004G012082P03LogP6 q11EdgeS004G012082P03LogPositive
    q11EdgeS004G012082P03LogDown_exact q11EdgeS004G012082P03LogUp_exact q11EdgeS004G012082P03LogY_exact q11EdgeS004G012082P03LogH0_exact q11EdgeS004G012082P03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G012082P03LogDown = N3.frac (769388011921) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G012082P03LogUp = N3.frac (384694005961) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G012082P03LogY = N3.frac (-330123615855) (1868899639697) := rfl
  have hBridge7 : q11EdgeS004G012082P03LogH0 = N3.frac (3677367637565954033450474071863875809005679930987962528872832827506511466278097745128901917571857143543409948908535936794068) (3638797125932640234927125559121094453751154431824593736051308310550538469125120701331078100629948550706543583640088029706343) := rfl
  have hBridge8 : q11EdgeS004G012082P03LogP6 = N3.frac (1675402347665646017700290952937984744914245367310841086599796666736226430862052519014182229914190085290818799530269917348222391465087890625) (1815648451532443203930433502153309051677057857981121900154405828911155673077938263133708262752896042349485303469954316777268622433955147784528360641) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (769388011921 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 769388011920 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G012082P03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1868899639697 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1868899639696 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-330123615855 : Int) * 1 < (0 : Int) * 1868899639697 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 330123615854 rfl
  have hBridge16 : q11EdgeS004G012082P03LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G012082P03LogY) = N3.frac (330123615855) (1868899639697) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-330123615855) (1868899639697))
  have hInt18 : (1868899639697 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3638797125932640234927125559121094453751154431824593736051308310550538469125120701331078100629948550706543583640088029706343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6800546637585990470147230392493293096607837547734787983609693221093363128657276037529287810575877955143106638245187702443547065415498071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-330123615855 : Int) * (3677367637565954033450474071863875809005679930987962528872832827506511466278097745128901917571857143543409948908535936794068 : Int) * (6800546637585990470147230392493293096607837547734787983609693221093363128657276037529287810575877955143106638245187702443547065415498071 : Int) = (-1213985901341431876565392122667627801423618431050553052510749410493393068804743526613075314094464642014062259490266694128667464674748140 : Int) * 1868899639697 * 3638797125932640234927125559121094453751154431824593736051308310550538469125120701331078100629948550706543583640088029706343 := rfl
  have hBridge22 : (q11EdgeS004G012082P03LogY * q11EdgeS004G012082P03LogH0) = N3.frac (-1213985901341431876565392122667627801423618431050553052510749410493393068804743526613075314094464642014062259490266694128667464674748140) (6800546637585990470147230392493293096607837547734787983609693221093363128657276037529287810575877955143106638245187702443547065415498071) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6800546637585990470147230392493293096607837547734787983609693221093363128657276037529287810575877955143106638245187702443547065415498071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6800546637585990470147230392493293096607837547734787983609693221093363128657276037529287810575877955143106638245187702443547065415498071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-1213985901341431876565392122667627801423618431050553052510749410493393068804743526613075314094464642014062259490266694128667464674748140 : Int) * (6800546637585990470147230392493293096607837547734787983609693221093363128657276037529287810575877955143106638245187702443547065415498071 : Int) = (-2427971802682863753130784245335255602847236862101106105021498820986786137609487053226150628188929284028124518980533388257334929349496280 : Int) * 1 * 6800546637585990470147230392493293096607837547734787983609693221093363128657276037529287810575877955143106638245187702443547065415498071 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G012082P03LogY * q11EdgeS004G012082P03LogH0)) = N3.frac (-2427971802682863753130784245335255602847236862101106105021498820986786137609487053226150628188929284028124518980533388257334929349496280) (6800546637585990470147230392493293096607837547734787983609693221093363128657276037529287810575877955143106638245187702443547065415498071) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1868899639697 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1815648451532443203930433502153309051677057857981121900154405828911155673077938263133708262752896042349485303469954316777268622433955147784528360641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3393264736885399071331703466427337160335542184381941315026405062319175463239236342970197350394399218890250337008394326490087130666602306873163440993042975965777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (330123615855 : Int) * (1675402347665646017700290952937984744914245367310841086599796666736226430862052519014182229914190085290818799530269917348222391465087890625 : Int) * (3393264736885399071331703466427337160335542184381941315026405062319175463239236342970197350394399218890250337008394326490087130666602306873163440993042975965777 : Int) = (553089881023338881927701381069431159567920502555337477249622062930739470874201942283872977765159377329995951334543080639127169027130105448499755859375 : Int) * 1868899639697 * 1815648451532443203930433502153309051677057857981121900154405828911155673077938263133708262752896042349485303469954316777268622433955147784528360641 := rfl
  have hBridge32 : ((-q11EdgeS004G012082P03LogY) * q11EdgeS004G012082P03LogP6) = N3.frac (553089881023338881927701381069431159567920502555337477249622062930739470874201942283872977765159377329995951334543080639127169027130105448499755859375) (3393264736885399071331703466427337160335542184381941315026405062319175463239236342970197350394399218890250337008394326490087130666602306873163440993042975965777) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1868899639697 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1868899639697 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3492785863259576418251809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-330123615855 : Int) * (-330123615855 : Int) * (3492785863259576418251809 : Int) = (108981601745179607381025 : Int) * 1868899639697 * 1868899639697 := rfl
  have hBridge37 : (q11EdgeS004G012082P03LogY * q11EdgeS004G012082P03LogY) = N3.frac (108981601745179607381025) (3492785863259576418251809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G012082P03LogY ^ 2) = (q11EdgeS004G012082P03LogY * q11EdgeS004G012082P03LogY) := pow_two q11EdgeS004G012082P03LogY
  have hBridge39 : (q11EdgeS004G012082P03LogY ^ 2) = N3.frac (108981601745179607381025) (3492785863259576418251809) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3492785863259576418251809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3492785863259576418251809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3492785863259576418251809 - (108981601745179607381025 : Int) * 1) * (3492785863259576418251809 : Int) = (3383804261514396810870784 : Int) * 1 * 3492785863259576418251809 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G012082P03LogY ^ 2)) = N3.frac (3383804261514396810870784) (3492785863259576418251809) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (3393264736885399071331703466427337160335542184381941315026405062319175463239236342970197350394399218890250337008394326490087130666602306873163440993042975965777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3492785863259576418251809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (3287388384698696687048836900180760323430538446486819952608519279771483618728487953119183643048745725260747192455842023966822599253270778843753678727760368893952 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3383804261514396810870784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (553089881023338881927701381069431159567920502555337477249622062930739470874201942283872977765159377329995951334543080639127169027130105448499755859375 : Int) * 3492785863259576418251809 * (3287388384698696687048836900180760323430538446486819952608519279771483618728487953119183643048745725260747192455842023966822599253270778843753678727760368893952 : Int) = (553089881023338881927701381069431159567920502555337477249622062930739470874201942283872977765159377329995951334543080639127169027130105448499755859375 : Int) * 3393264736885399071331703466427337160335542184381941315026405062319175463239236342970197350394399218890250337008394326490087130666602306873163440993042975965777 * (3383804261514396810870784 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G012082P03LogY) * q11EdgeS004G012082P03LogP6) / ((1 : Rat) - (q11EdgeS004G012082P03LogY ^ 2))) = N3.frac (553089881023338881927701381069431159567920502555337477249622062930739470874201942283872977765159377329995951334543080639127169027130105448499755859375) (3287388384698696687048836900180760323430538446486819952608519279771483618728487953119183643048745725260747192455842023966822599253270778843753678727760368893952) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (3287388384698696687048836900180760323430538446486819952608519279771483618728487953119183643048745725260747192455842023966822599253270778843753678727760368893952 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1643694192349348343524418450090380161715269223243409976304259639885741809364243976559591821524372862630373596227921011983411299626635389421876839363880184446976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (553089881023338881927701381069431159567920502555337477249622062930739470874201942283872977765159377329995951334543080639127169027130105448499755859375 : Int) * (1643694192349348343524418450090380161715269223243409976304259639885741809364243976559591821524372862630373596227921011983411299626635389421876839363880184446976 : Int) = (553089881023338881927701381069431159567920502555337477249622062930739470874201942283872977765159377329995951334543080639127169027130105448499755859375 : Int) * 1 * 3287388384698696687048836900180760323430538446486819952608519279771483618728487953119183643048745725260747192455842023966822599253270778843753678727760368893952 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G012082P03LogY) * q11EdgeS004G012082P03LogP6) / ((1 : Rat) - (q11EdgeS004G012082P03LogY ^ 2)))) = N3.frac (553089881023338881927701381069431159567920502555337477249622062930739470874201942283872977765159377329995951334543080639127169027130105448499755859375) (1643694192349348343524418450090380161715269223243409976304259639885741809364243976559591821524372862630373596227921011983411299626635389421876839363880184446976) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS004G012082P03LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS004G012082P03LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS004G012082P03LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G012082P03LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((384694005961 : Int) * 1099511627776 - (769388011921 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS004G012082P03LogUp - q11EdgeS004G012082P03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (769388011921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (769388011921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (769388011921 : Int) = (1 : Int) * 1099511627776 * (769388011921 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G012082P03LogUp - q11EdgeS004G012082P03LogDown) / q11EdgeS004G012082P03LogDown) = N3.frac (1) (769388011921) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (6800546637585990470147230392493293096607837547734787983609693221093363128657276037529287810575877955143106638245187702443547065415498071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1643694192349348343524418450090380161715269223243409976304259639885741809364243976559591821524372862630373596227921011983411299626635389421876839363880184446976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (11505859346445438404670929150632661132006884562703869834129817479200192665549707835917142750670610038412615173595447083883879097386447725953137875547161291128832 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-2427971802682863753130784245335255602847236862101106105021498820986786137609487053226150628188929284028124518980533388257334929349496280 : Int) * 1643694192349348343524418450090380161715269223243409976304259639885741809364243976559591821524372862630373596227921011983411299626635389421876839363880184446976 - (553089881023338881927701381069431159567920502555337477249622062930739470874201942283872977765159377329995951334543080639127169027130105448499755859375 : Int) * 6800546637585990470147230392493293096607837547734787983609693221093363128657276037529287810575877955143106638245187702443547065415498071) * (11505859346445438404670929150632661132006884562703869834129817479200192665549707835917142750670610038412615173595447083883879097386447725953137875547161291128832 : Int) = (-4107890670249162443018698860563712188207794875467070030404266535089352795829235953821254115117859489455319961710683687215528817769374584783350978468267575357385 : Int) * 6800546637585990470147230392493293096607837547734787983609693221093363128657276037529287810575877955143106638245187702443547065415498071 * 1643694192349348343524418450090380161715269223243409976304259639885741809364243976559591821524372862630373596227921011983411299626635389421876839363880184446976 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G012082P03LogY * q11EdgeS004G012082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS004G012082P03LogY) * q11EdgeS004G012082P03LogP6) / ((1 : Rat) - (q11EdgeS004G012082P03LogY ^ 2))))) = N3.frac (-4107890670249162443018698860563712188207794875467070030404266535089352795829235953821254115117859489455319961710683687215528817769374584783350978468267575357385) (11505859346445438404670929150632661132006884562703869834129817479200192665549707835917142750670610038412615173595447083883879097386447725953137875547161291128832) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G012082P03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (11505859346445438404670929150632661132006884562703869834129817479200192665549707835917142750670610038412615173595447083883879097386447725953137875547161291128832 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (5486421273443907930694069457355814519885484963752684514107617129898163159155706327398845076880745906072909914777492086355151699727271903015679300092297216000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-4107890670249162443018698860563712188207794875467070030404266535089352795829235953821254115117859489455319961710683687215528817769374584783350978468267575357385 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 11505859346445438404670929150632661132006884562703869834129817479200192665549707835917142750670610038412615173595447083883879097386447725953137875547161291128832) * (5486421273443907930694069457355814519885484963752684514107617129898163159155706327398845076880745906072909914777492086355151699727271903015679300092297216000000000000000000000 : Int) = (5646999960692757992177845330305716006048367287023439401673733334057578009609539035011757187178059268738316655497217962570783253381236414293697346958062960851415333586596538019 : Int) * 11505859346445438404670929150632661132006884562703869834129817479200192665549707835917142750670610038412615173595447083883879097386447725953137875547161291128832 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G012082P03LogY * q11EdgeS004G012082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS004G012082P03LogY) * q11EdgeS004G012082P03LogP6) / ((1 : Rat) - (q11EdgeS004G012082P03LogY ^ 2))))) + ((q11EdgeS004G012082P03LogK : Rat) * L2.lo)) = N3.frac (5646999960692757992177845330305716006048367287023439401673733334057578009609539035011757187178059268738316655497217962570783253381236414293697346958062960851415333586596538019) (5486421273443907930694069457355814519885484963752684514107617129898163159155706327398845076880745906072909914777492086355151699727271903015679300092297216000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (6800546637585990470147230392493293096607837547734787983609693221093363128657276037529287810575877955143106638245187702443547065415498071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1643694192349348343524418450090380161715269223243409976304259639885741809364243976559591821524372862630373596227921011983411299626635389421876839363880184446976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (11505859346445438404670929150632661132006884562703869834129817479200192665549707835917142750670610038412615173595447083883879097386447725953137875547161291128832 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-2427971802682863753130784245335255602847236862101106105021498820986786137609487053226150628188929284028124518980533388257334929349496280 : Int) * 1643694192349348343524418450090380161715269223243409976304259639885741809364243976559591821524372862630373596227921011983411299626635389421876839363880184446976 + (553089881023338881927701381069431159567920502555337477249622062930739470874201942283872977765159377329995951334543080639127169027130105448499755859375 : Int) * 6800546637585990470147230392493293096607837547734787983609693221093363128657276037529287810575877955143106638245187702443547065415498071) * (11505859346445438404670929150632661132006884562703869834129817479200192665549707835917142750670610038412615173595447083883879097386447725953137875547161291128832 : Int) = (-4107890662505904108691954513575892853235758641516182994629541853594643914798883361582426923143637800743088679090740368531925688821594218403529502189270993326135 : Int) * 6800546637585990470147230392493293096607837547734787983609693221093363128657276037529287810575877955143106638245187702443547065415498071 * 1643694192349348343524418450090380161715269223243409976304259639885741809364243976559591821524372862630373596227921011983411299626635389421876839363880184446976 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G012082P03LogY * q11EdgeS004G012082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS004G012082P03LogY) * q11EdgeS004G012082P03LogP6) / ((1 : Rat) - (q11EdgeS004G012082P03LogY ^ 2))))) = N3.frac (-4107890662505904108691954513575892853235758641516182994629541853594643914798883361582426923143637800743088679090740368531925688821594218403529502189270993326135) (11505859346445438404670929150632661132006884562703869834129817479200192665549707835917142750670610038412615173595447083883879097386447725953137875547161291128832) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (11505859346445438404670929150632661132006884562703869834129817479200192665549707835917142750670610038412615173595447083883879097386447725953137875547161291128832 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (769388011921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (11505859346445438404670929150632661132006884562703869834129817479200192665549707835917142750670610038412615173595447083883879097386447725953137875547161291128832 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-4107890662505904108691954513575892853235758641516182994629541853594643914798883361582426923143637800743088679090740368531925688821594218403529502189270993326135 : Int) * 769388011921 + (1 : Int) * 11505859346445438404670929150632661132006884562703869834129817479200192665549707835917142750670610038412615173595447083883879097386447725953137875547161291128832) * (11505859346445438404670929150632661132006884562703869834129817479200192665549707835917142750670610038412615173595447083883879097386447725953137875547161291128832 : Int) = (-4107890662490949548485436961725883243589301841388555100457483355919842037595330648878306479765137827731328121653900945550240653807769494470244977713624997285943 : Int) * 11505859346445438404670929150632661132006884562703869834129817479200192665549707835917142750670610038412615173595447083883879097386447725953137875547161291128832 * 769388011921 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G012082P03LogY * q11EdgeS004G012082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS004G012082P03LogY) * q11EdgeS004G012082P03LogP6) / ((1 : Rat) - (q11EdgeS004G012082P03LogY ^ 2))))) + ((q11EdgeS004G012082P03LogUp - q11EdgeS004G012082P03LogDown) / q11EdgeS004G012082P03LogDown)) = N3.frac (-4107890662490949548485436961725883243589301841388555100457483355919842037595330648878306479765137827731328121653900945550240653807769494470244977713624997285943) (11505859346445438404670929150632661132006884562703869834129817479200192665549707835917142750670610038412615173595447083883879097386447725953137875547161291128832) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G012082P03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (11505859346445438404670929150632661132006884562703869834129817479200192665549707835917142750670610038412615173595447083883879097386447725953137875547161291128832 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (5486421273443907930694069457355814519885484963752684514107617129898163159155706327398845076880745906072909914777492086355151699727271903015679300092297216000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-4107890662490949548485436961725883243589301841388555100457483355919842037595330648878306479765137827731328121653900945550240653807769494470244977713624997285943 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 11505859346445438404670929150632661132006884562703869834129817479200192665549707835917142750670610038412615173595447083883879097386447725953137875547161291128832) * (5486421273443907930694069457355814519885484963752684514107617129898163159155706327398845076880745906072909914777492086355151699727271903015679300092297216000000000000000000000 : Int) = (5646999964392162181552899507366186501953211042926578636317095831527918022113241646887934031147319044565641582616532138053587262966042849154343479879956783294112990099378788701 : Int) * 11505859346445438404670929150632661132006884562703869834129817479200192665549707835917142750670610038412615173595447083883879097386447725953137875547161291128832 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G012082P03LogY * q11EdgeS004G012082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS004G012082P03LogY) * q11EdgeS004G012082P03LogP6) / ((1 : Rat) - (q11EdgeS004G012082P03LogY ^ 2))))) + ((q11EdgeS004G012082P03LogUp - q11EdgeS004G012082P03LogDown) / q11EdgeS004G012082P03LogDown)) + ((q11EdgeS004G012082P03LogK : Rat) * L2.hi)) = N3.frac (5646999964392162181552899507366186501953211042926578636317095831527918022113241646887934031147319044565641582616532138053587262966042849154343479879956783294112990099378788701) (5486421273443907930694069457355814519885484963752684514107617129898163159155706327398845076880745906072909914777492086355151699727271903015679300092297216000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (5486421273443907930694069457355814519885484963752684514107617129898163159155706327398845076880745906072909914777492086355151699727271903015679300092297216000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1131692556837 : Int) * 5486421273443907930694069457355814519885484963752684514107617129898163159155706327398845076880745906072909914777492086355151699727271903015679300092297216000000000000000000000 ≤ (5646999960692757992177845330305716006048367287023439401673733334057578009609539035011757187178059268738316655497217962570783253381236414293697346958062960851415333586596538019 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3656662005902938181327318249483718069257054107317809880687353239167774710091387636193891543699108472570551519872909433121490273023885269486001629656970513244803773036960415744 rfl
  have hInt115 : (5646999960692757992177845330305716006048367287023439401673733334057578009609539035011757187178059268738316655497217962570783253381236414293697346958062960851415333586596538019 : Int) * 1099511627776 < ((1131692556837 : Int)+1) * 5486421273443907930694069457355814519885484963752684514107617129898163159155706327398845076880745906072909914777492086355151699727271903015679300092297216000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1829759267540969749366751207872096450628430856434874633420263890730388449064318691204953533181637433502358394904582653233661426703386633529677670435326702755196226963039584255 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G012082P03LogY * q11EdgeS004G012082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS004G012082P03LogY) * q11EdgeS004G012082P03LogP6) / ((1 : Rat) - (q11EdgeS004G012082P03LogY ^ 2))))) + ((q11EdgeS004G012082P03LogK : Rat) * L2.lo))) = N3.frac (1131692556837) 1099511627776 := root129_rdn_cert (1131692556837 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (5486421273443907930694069457355814519885484963752684514107617129898163159155706327398845076880745906072909914777492086355151699727271903015679300092297216000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1131692557580 : Int)-1) * 5486421273443907930694069457355814519885484963752684514107617129898163159155706327398845076880745906072909914777492086355151699727271903015679300092297216000000000000000000000 < (5646999964392162181552899507366186501953211042926578636317095831527918022113241646887934031147319044565641582616532138053587262966042849154343479879956783294112990099378788701 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 269999171642835994273814628226044370237439873920210840481672282860962627555243774530029523888533883089090408822928632968958186896474563923100743781657038234543971043666558975 rfl
  have hInt119 : (5646999964392162181552899507366186501953211042926578636317095831527918022113241646887934031147319044565641582616532138053587262966042849154343479879956783294112990099378788701 : Int) * 1099511627776 ≤ (1131692557580 : Int) * 5486421273443907930694069457355814519885484963752684514107617129898163159155706327398845076880745906072909914777492086355151699727271903015679300092297216000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5216422101801071936420254829129770149648045089832473673625944847037200531600462552868815552992212022983819505954563453386193512830797339092578556310640177765456028956333441024 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G012082P03LogY * q11EdgeS004G012082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS004G012082P03LogY) * q11EdgeS004G012082P03LogP6) / ((1 : Rat) - (q11EdgeS004G012082P03LogY ^ 2))))) + ((q11EdgeS004G012082P03LogUp - q11EdgeS004G012082P03LogDown) / q11EdgeS004G012082P03LogDown)) + ((q11EdgeS004G012082P03LogK : Rat) * L2.hi))) = N3.frac (1131692557580) 1099511627776 := root129_rup_cert (1131692557580 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G012082P03LogPositive.lo = N3.frac (1131692556837) (1099511627776) := rfl
  have hBridge122 : q11EdgeS004G012082P03LogPositive.hi = N3.frac (282923139395) (274877906944) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1131692556837 : Int) * 1099511627776 = (1131692556837 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G012082P03LogY * q11EdgeS004G012082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS004G012082P03LogY) * q11EdgeS004G012082P03LogP6) / ((1 : Rat) - (q11EdgeS004G012082P03LogY ^ 2))))) + ((q11EdgeS004G012082P03LogK : Rat) * L2.lo))) = q11EdgeS004G012082P03LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1131692557580 : Int) * 274877906944 = (282923139395 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G012082P03LogY * q11EdgeS004G012082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS004G012082P03LogY) * q11EdgeS004G012082P03LogP6) / ((1 : Rat) - (q11EdgeS004G012082P03LogY ^ 2))))) + ((q11EdgeS004G012082P03LogUp - q11EdgeS004G012082P03LogDown) / q11EdgeS004G012082P03LogDown)) + ((q11EdgeS004G012082P03LogK : Rat) * L2.hi))) = q11EdgeS004G012082P03LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G012082P03LogValue : QI := ⟨((1131692556837 : Rat) / 1099511627776), ((282923139395 : Rat) / 274877906944)⟩
theorem q11EdgeS004G012082P03LogValue_exact : logI q11EdgeS004G012082P03LogArgument = q11EdgeS004G012082P03LogValue := by
  refine q11LogI082_exact q11EdgeS004G012082P03LogArgument q11EdgeS004G012082P03LogK q11EdgeS004G012082P03LogPositive q11EdgeS004G012082P03LogValue q11EdgeS004G012082P03LogK_exact q11EdgeS004G012082P03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G012082P03LogArgument = N3.frac (5402116009372474121308862791106295478422001) (1930004521408328671590440193180107251562500) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1930004521408328671590440193180107251562500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1930004521408328671590440193180107251562499 rfl
  have hInt7 : (0 : Int) * 1930004521408328671590440193180107251562500 < (5402116009372474121308862791106295478422001 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5402116009372474121308862791106295478422000 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G012082P03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G012082P03LogPositive.lo = N3.frac (1131692556837) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G012082P03LogPositive.hi = N3.frac (282923139395) (274877906944) := rfl
  have hBridge11 : q11EdgeS004G012082P03LogValue.lo = N3.frac (1131692556837) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G012082P03LogValue.hi = N3.frac (282923139395) (274877906944) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1131692556837 : Int) * 1099511627776 = (1131692556837 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G012082P03LogPositive.lo = q11EdgeS004G012082P03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (282923139395 : Int) * 274877906944 = (282923139395 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS004G012082P03LogPositive.hi = q11EdgeS004G012082P03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G012082P03AtanMagnitude : Rat := ((2118806480463021288999 : Rat) / 955392645837500000000)
def q11EdgeS004G012082P03AtanReduced : Rat := ((955392645837500000000 : Rat) / 2118806480463021288999)
def q11EdgeS004G012082P03AtanRatio : Rat := ((-208021188788021288999 : Rat) / 5193005606763542577998)
def q11EdgeS004G012082P03AtanDown : Rat := ((-44044188129 : Rat) / 1099511627776)
def q11EdgeS004G012082P03AtanUp : Rat := ((-1376380879 : Rat) / 34359738368)
def q11EdgeS004G012082P03AtanIndex : Nat := 2
theorem q11EdgeS004G012082P03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G012082P03AtanArgument = q11EdgeS004G012082P03AtanMagnitude := by
  have hBridge1 : q11EdgeS004G012082P03AtanArgument = N3.frac (2118806480463021288999) (955392645837500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (955392645837500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 955392645837499999999 rfl
  have hInt5 : (0 : Int) * 955392645837500000000 ≤ (2118806480463021288999 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2118806480463021288999 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G012082P03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G012082P03AtanMagnitude = N3.frac (2118806480463021288999) (955392645837500000000) := rfl
  have hInt8 : (955392645837500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (955392645837500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2118806480463021288999 : Int) * 955392645837500000000 = (2118806480463021288999 : Int) * 955392645837500000000 := rfl
  have hBridge11 : q11EdgeS004G012082P03AtanArgument = q11EdgeS004G012082P03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G012082P03AtanReduced_exact : q11AtanPArg082 q11EdgeS004G012082P03AtanMagnitude = q11EdgeS004G012082P03AtanReduced := by
  have hBridge1 : q11EdgeS004G012082P03AtanMagnitude = N3.frac (2118806480463021288999) (955392645837500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (955392645837500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 955392645837499999999 rfl
  have hInt5 : (1 : Int) * 955392645837500000000 < (2118806480463021288999 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1163413834625521288998 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G012082P03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (955392645837500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2118806480463021288999 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2118806480463021288999 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 955392645837500000000 * (2118806480463021288999 : Int) = (955392645837500000000 : Int) * 1 * (2118806480463021288999 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G012082P03AtanMagnitude) = N3.frac (955392645837500000000) (2118806480463021288999) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G012082P03AtanReduced = N3.frac (955392645837500000000) (2118806480463021288999) := rfl
  have hInt14 : (2118806480463021288999 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2118806480463021288999 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (955392645837500000000 : Int) * 2118806480463021288999 = (955392645837500000000 : Int) * 2118806480463021288999 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G012082P03AtanMagnitude) = q11EdgeS004G012082P03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G012082P03AtanIndex_exact : atIdx q11EdgeS004G012082P03AtanReduced = q11EdgeS004G012082P03AtanIndex := by
  have hBridge1 : q11EdgeS004G012082P03AtanReduced = N3.frac (955392645837500000000) (2118806480463021288999) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (2118806480463021288999 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2118806480463021288998 rfl
  have hInt12 : (1 : Int) * 2118806480463021288999 ≤ (955392645837500000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5524334686236978711001 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G012082P03AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (2118806480463021288999 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2118806480463021288998 rfl
  have hInt24 : (3 : Int) * 2118806480463021288999 ≤ (955392645837500000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1286721725310936133003 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G012082P03AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (2118806480463021288999 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2118806480463021288998 rfl
  have hInt35 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt36 : (955392645837500000000 : Int) * 8 < (5 : Int) * 2118806480463021288999 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2950891235615106444994 rfl
  have hBridge37 : q11EdgeS004G012082P03AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS004G012082P03AtanIndex]
theorem q11EdgeS004G012082P03AtanRatio_exact : (q11EdgeS004G012082P03AtanReduced - (q11EdgeS004G012082P03AtanIndex : Rat) / 4) / (1 + q11EdgeS004G012082P03AtanReduced * ((q11EdgeS004G012082P03AtanIndex : Rat) / 4)) = q11EdgeS004G012082P03AtanRatio := by
  have hBridge1 : q11EdgeS004G012082P03AtanReduced = N3.frac (955392645837500000000) (2118806480463021288999) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS004G012082P03AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS004G012082P03AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G012082P03AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G012082P03AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (2118806480463021288999 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4237612960926042577998 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((955392645837500000000 : Int) * 2 - (1 : Int) * 2118806480463021288999) * (4237612960926042577998 : Int) = (-208021188788021288999 : Int) * 2118806480463021288999 * 2 := rfl
  have hBridge16 : (q11EdgeS004G012082P03AtanReduced - ((q11EdgeS004G012082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (-208021188788021288999) (4237612960926042577998) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (2118806480463021288999 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2118806480463021288999 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (955392645837500000000 : Int) * (1 : Int) * (2118806480463021288999 : Int) = (477696322918750000000 : Int) * 2118806480463021288999 * 2 := rfl
  have hBridge22 : (q11EdgeS004G012082P03AtanReduced * ((q11EdgeS004G012082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (477696322918750000000) (2118806480463021288999) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2118806480463021288999 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2118806480463021288999 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 2118806480463021288999 + (477696322918750000000 : Int) * 1) * (2118806480463021288999 : Int) = (2596502803381771288999 : Int) * 1 * 2118806480463021288999 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G012082P03AtanReduced * ((q11EdgeS004G012082P03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (2596502803381771288999) (2118806480463021288999) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (4237612960926042577998 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2118806480463021288999 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5193005606763542577998 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2596502803381771288999 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-208021188788021288999 : Int) * 2118806480463021288999 * (5193005606763542577998 : Int) = (-208021188788021288999 : Int) * 4237612960926042577998 * (2596502803381771288999 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G012082P03AtanReduced - ((q11EdgeS004G012082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G012082P03AtanReduced * ((q11EdgeS004G012082P03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-208021188788021288999) (5193005606763542577998) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G012082P03AtanRatio = N3.frac (-208021188788021288999) (5193005606763542577998) := rfl
  have hInt35 : (5193005606763542577998 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (5193005606763542577998 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-208021188788021288999 : Int) * 5193005606763542577998 = (-208021188788021288999 : Int) * 5193005606763542577998 := rfl
  have hBridge38 : ((q11EdgeS004G012082P03AtanReduced - ((q11EdgeS004G012082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G012082P03AtanReduced * ((q11EdgeS004G012082P03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G012082P03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G012082P03AtanDown_exact : rdn q11EdgeS004G012082P03AtanRatio = q11EdgeS004G012082P03AtanDown := by
  have hBridge1 : q11EdgeS004G012082P03AtanRatio = N3.frac (-208021188788021288999) (5193005606763542577998) := rfl
  have hInt2 : 0 < (5193005606763542577998 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-44044188129 : Int) * 5193005606763542577998 ≤ (-208021188788021288999 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3029376046413356549518 rfl
  have hInt4 : (-208021188788021288999 : Int) * 1099511627776 < ((-44044188129 : Int)+1) * 5193005606763542577998 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2163629560350186028479 rfl
  have hBridge5 : (rdn q11EdgeS004G012082P03AtanRatio) = N3.frac (-44044188129) 1099511627776 := root129_rdn_cert (-44044188129 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G012082P03AtanDown = N3.frac (-44044188129) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-44044188129 : Int) * 1099511627776 = (-44044188129 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G012082P03AtanRatio) = q11EdgeS004G012082P03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G012082P03AtanUp_exact : rup q11EdgeS004G012082P03AtanRatio = q11EdgeS004G012082P03AtanUp := by
  have hBridge1 : q11EdgeS004G012082P03AtanRatio = N3.frac (-208021188788021288999) (5193005606763542577998) := rfl
  have hInt2 : 0 < (5193005606763542577998 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-44044188128 : Int)-1) * 5193005606763542577998 < (-208021188788021288999 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3029376046413356549517 rfl
  have hInt4 : (-208021188788021288999 : Int) * 1099511627776 ≤ (-44044188128 : Int) * 5193005606763542577998 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2163629560350186028480 rfl
  have hBridge5 : (rup q11EdgeS004G012082P03AtanRatio) = N3.frac (-44044188128) 1099511627776 := root129_rup_cert (-44044188128 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G012082P03AtanUp = N3.frac (-1376380879) (34359738368) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-44044188128 : Int) * 34359738368 = (-1376380879 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G012082P03AtanRatio) = q11EdgeS004G012082P03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G012082P03AtanH0 : Rat := ((993634954888327548689747055844357457644061403926766837263937965833840376680408753433308227173777603336772062294017590117277 : Rat) / (385 * 2 ^ 400))
def q11EdgeS004G012082P03AtanH1 : Rat := ((821564165024417982995835022644869997862782258225533021319264435926499950731019295902393223877744489 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS004G012082P03AtanH2 : Rat := ((135891484922189282409818192850274922357976655000283567599630883374610600477 : Rat) / (385 * 2 ^ 240))
def q11EdgeS004G012082P03AtanH3 : Rat := ((16056480003242283547761333860140495356972278021255 : Rat) / (77 * 2 ^ 160))
def q11EdgeS004G012082P03AtanH4 : Rat := ((13280725001189436221082167 : Rat) / (99 * 2 ^ 80))
def q11EdgeS004G012082P03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G012082P03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G012082P03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G012082P03AtanP1 : Rat := ((1939890507942744520641 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G012082P03AtanP2 : Rat := ((3763175182806359342124250141172628875050881 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G012082P03AtanP3 : Rat := ((7300147816851758890820486846471510920946659780326304892829734721 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G012082P03AtanP4 : Rat := ((14161487456489676052761865971872720208750283086644559444521891421349774684580338876161 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G012082P03AtanP5 : Rat := ((27471735095194562821989868925368581304999569695607438431816985384637584798657362152915821051686738607339201 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G012082P03AtanP6 : Rat := ((53292158147885501469889012208743201543431361878217802961865441536733419035404786072624707011534022019965067421737569971232947841 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G012082P03AtanH6_exact : hsum (-q11EdgeS004G012082P03AtanDown ^ 2) 6 0 = q11EdgeS004G012082P03AtanH6 := by
  have hBridge1 : q11EdgeS004G012082P03AtanDown = N3.frac (-44044188129) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-44044188129 : Int) * (-44044188129 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1939890507942744520641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G012082P03AtanDown * q11EdgeS004G012082P03AtanDown) = N3.frac (1939890507942744520641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G012082P03AtanDown ^ 2) = (q11EdgeS004G012082P03AtanDown * q11EdgeS004G012082P03AtanDown) := pow_two q11EdgeS004G012082P03AtanDown
  have hBridge8 : (q11EdgeS004G012082P03AtanDown ^ 2) = N3.frac (1939890507942744520641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G012082P03AtanDown ^ 2)) = N3.frac (-1939890507942744520641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1939890507942744520641) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G012082P03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G012082P03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G012082P03AtanH5_exact : hsum (-q11EdgeS004G012082P03AtanDown ^ 2) 5 1 = q11EdgeS004G012082P03AtanH5 := by
  have hBridge1 : q11EdgeS004G012082P03AtanDown = N3.frac (-44044188129) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-44044188129 : Int) * (-44044188129 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1939890507942744520641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G012082P03AtanDown * q11EdgeS004G012082P03AtanDown) = N3.frac (1939890507942744520641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G012082P03AtanDown ^ 2) = (q11EdgeS004G012082P03AtanDown * q11EdgeS004G012082P03AtanDown) := pow_two q11EdgeS004G012082P03AtanDown
  have hBridge8 : (q11EdgeS004G012082P03AtanDown ^ 2) = N3.frac (1939890507942744520641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G012082P03AtanDown ^ 2)) = N3.frac (-1939890507942744520641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1939890507942744520641) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G012082P03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G012082P03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1939890507942744520641 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G012082P03AtanDown ^ 2)) * q11EdgeS004G012082P03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G012082P03AtanDown ^ 2)) * q11EdgeS004G012082P03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G012082P03AtanDown ^ 2)) * q11EdgeS004G012082P03AtanH6)) = q11EdgeS004G012082P03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G012082P03AtanDown ^ 2) 5 0 q11EdgeS004G012082P03AtanH6 q11EdgeS004G012082P03AtanH5 q11EdgeS004G012082P03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_7bf411d016605021 : q11EdgeS004G012082P03AtanH4 = N3.frac (13280725001189436221082167) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G012082P03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G012082P03AtanH4_exact : hsum (-q11EdgeS004G012082P03AtanDown ^ 2) 4 2 = q11EdgeS004G012082P03AtanH4 := by
  have hBridge1 : q11EdgeS004G012082P03AtanDown = N3.frac (-44044188129) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-44044188129 : Int) * (-44044188129 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1939890507942744520641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G012082P03AtanDown * q11EdgeS004G012082P03AtanDown) = N3.frac (1939890507942744520641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G012082P03AtanDown ^ 2) = (q11EdgeS004G012082P03AtanDown * q11EdgeS004G012082P03AtanDown) := pow_two q11EdgeS004G012082P03AtanDown
  have hBridge8 : (q11EdgeS004G012082P03AtanDown ^ 2) = N3.frac (1939890507942744520641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G012082P03AtanDown ^ 2)) = N3.frac (-1939890507942744520641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1939890507942744520641) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G012082P03AtanH4 = N3.frac (13280725001189436221082167) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_7bf411d016605021
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G012082P03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1939890507942744520641 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-1939890507942744520641 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G012082P03AtanDown ^ 2)) * q11EdgeS004G012082P03AtanH5) = N3.frac (-1939890507942744520641) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-1939890507942744520641 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13280725001189436221082167 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G012082P03AtanDown ^ 2)) * q11EdgeS004G012082P03AtanH5)) = N3.frac (13280725001189436221082167) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13280725001189436221082167 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13280725001189436221082167 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G012082P03AtanDown ^ 2)) * q11EdgeS004G012082P03AtanH5)) = q11EdgeS004G012082P03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G012082P03AtanDown ^ 2) 4 1 q11EdgeS004G012082P03AtanH5 q11EdgeS004G012082P03AtanH4 q11EdgeS004G012082P03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_e8846227697f7c57 : q11EdgeS004G012082P03AtanH3 = N3.frac (16056480003242283547761333860140495356972278021255) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G012082P03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G012082P03AtanH3_exact : hsum (-q11EdgeS004G012082P03AtanDown ^ 2) 3 3 = q11EdgeS004G012082P03AtanH3 := by
  have hBridge1 : q11EdgeS004G012082P03AtanDown = N3.frac (-44044188129) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-44044188129 : Int) * (-44044188129 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1939890507942744520641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G012082P03AtanDown * q11EdgeS004G012082P03AtanDown) = N3.frac (1939890507942744520641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G012082P03AtanDown ^ 2) = (q11EdgeS004G012082P03AtanDown * q11EdgeS004G012082P03AtanDown) := pow_two q11EdgeS004G012082P03AtanDown
  have hBridge8 : (q11EdgeS004G012082P03AtanDown ^ 2) = N3.frac (1939890507942744520641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G012082P03AtanDown ^ 2)) = N3.frac (-1939890507942744520641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1939890507942744520641) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G012082P03AtanH3 = N3.frac (16056480003242283547761333860140495356972278021255) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e8846227697f7c57
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G012082P03AtanH4 = N3.frac (13280725001189436221082167) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_7bf411d016605021
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1939890507942744520641 : Int) * (13280725001189436221082167 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-2862572485378364639885614248373979891854278783 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G012082P03AtanDown ^ 2)) * q11EdgeS004G012082P03AtanH4) = N3.frac (-2862572485378364639885614248373979891854278783) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-2862572485378364639885614248373979891854278783 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16056480003242283547761333860140495356972278021255 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G012082P03AtanDown ^ 2)) * q11EdgeS004G012082P03AtanH4)) = N3.frac (16056480003242283547761333860140495356972278021255) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16056480003242283547761333860140495356972278021255 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16056480003242283547761333860140495356972278021255 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G012082P03AtanDown ^ 2)) * q11EdgeS004G012082P03AtanH4)) = q11EdgeS004G012082P03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G012082P03AtanDown ^ 2) 3 2 q11EdgeS004G012082P03AtanH4 q11EdgeS004G012082P03AtanH3 q11EdgeS004G012082P03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_e4b26b54b0dfbc95 : q11EdgeS004G012082P03AtanH2 = N3.frac (135891484922189282409818192850274922357976655000283567599630883374610600477) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G012082P03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G012082P03AtanH2_exact : hsum (-q11EdgeS004G012082P03AtanDown ^ 2) 2 4 = q11EdgeS004G012082P03AtanH2 := by
  have hBridge1 : q11EdgeS004G012082P03AtanDown = N3.frac (-44044188129) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-44044188129 : Int) * (-44044188129 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1939890507942744520641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G012082P03AtanDown * q11EdgeS004G012082P03AtanDown) = N3.frac (1939890507942744520641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G012082P03AtanDown ^ 2) = (q11EdgeS004G012082P03AtanDown * q11EdgeS004G012082P03AtanDown) := pow_two q11EdgeS004G012082P03AtanDown
  have hBridge8 : (q11EdgeS004G012082P03AtanDown ^ 2) = N3.frac (1939890507942744520641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G012082P03AtanDown ^ 2)) = N3.frac (-1939890507942744520641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1939890507942744520641) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G012082P03AtanH2 = N3.frac (135891484922189282409818192850274922357976655000283567599630883374610600477) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e4b26b54b0dfbc95
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G012082P03AtanH3 = N3.frac (16056480003242283547761333860140495356972278021255) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e8846227697f7c57
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-1939890507942744520641 : Int) * (16056480003242283547761333860140495356972278021255 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-31147813149262193619142941385960672147921011827818435146558824984224455 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G012082P03AtanDown ^ 2)) * q11EdgeS004G012082P03AtanH3) = N3.frac (-31147813149262193619142941385960672147921011827818435146558824984224455) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-31147813149262193619142941385960672147921011827818435146558824984224455 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135891484922189282409818192850274922357976655000283567599630883374610600477 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G012082P03AtanDown ^ 2)) * q11EdgeS004G012082P03AtanH3)) = N3.frac (135891484922189282409818192850274922357976655000283567599630883374610600477) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135891484922189282409818192850274922357976655000283567599630883374610600477 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135891484922189282409818192850274922357976655000283567599630883374610600477 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G012082P03AtanDown ^ 2)) * q11EdgeS004G012082P03AtanH3)) = q11EdgeS004G012082P03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G012082P03AtanDown ^ 2) 2 3 q11EdgeS004G012082P03AtanH3 q11EdgeS004G012082P03AtanH2 q11EdgeS004G012082P03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_af06a8f42df2c833 : q11EdgeS004G012082P03AtanH1 = N3.frac (821564165024417982995835022644869997862782258225533021319264435926499950731019295902393223877744489) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G012082P03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G012082P03AtanH1_exact : hsum (-q11EdgeS004G012082P03AtanDown ^ 2) 1 5 = q11EdgeS004G012082P03AtanH1 := by
  have hBridge1 : q11EdgeS004G012082P03AtanDown = N3.frac (-44044188129) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-44044188129 : Int) * (-44044188129 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1939890507942744520641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G012082P03AtanDown * q11EdgeS004G012082P03AtanDown) = N3.frac (1939890507942744520641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G012082P03AtanDown ^ 2) = (q11EdgeS004G012082P03AtanDown * q11EdgeS004G012082P03AtanDown) := pow_two q11EdgeS004G012082P03AtanDown
  have hBridge8 : (q11EdgeS004G012082P03AtanDown ^ 2) = N3.frac (1939890507942744520641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G012082P03AtanDown ^ 2)) = N3.frac (-1939890507942744520641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1939890507942744520641) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G012082P03AtanH1 = N3.frac (821564165024417982995835022644869997862782258225533021319264435926499950731019295902393223877744489) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_af06a8f42df2c833
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G012082P03AtanH2 = N3.frac (135891484922189282409818192850274922357976655000283567599630883374610600477) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e4b26b54b0dfbc95
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-1939890507942744520641 : Int) * (135891484922189282409818192850274922357976655000283567599630883374610600477 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-263614601710799575416111410135855419752994293926098370115527695018214564842438618815726530945757 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G012082P03AtanDown ^ 2)) * q11EdgeS004G012082P03AtanH2) = N3.frac (-263614601710799575416111410135855419752994293926098370115527695018214564842438618815726530945757) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-263614601710799575416111410135855419752994293926098370115527695018214564842438618815726530945757 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (821564165024417982995835022644869997862782258225533021319264435926499950731019295902393223877744489 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G012082P03AtanDown ^ 2)) * q11EdgeS004G012082P03AtanH2)) = N3.frac (821564165024417982995835022644869997862782258225533021319264435926499950731019295902393223877744489) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (821564165024417982995835022644869997862782258225533021319264435926499950731019295902393223877744489 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (821564165024417982995835022644869997862782258225533021319264435926499950731019295902393223877744489 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G012082P03AtanDown ^ 2)) * q11EdgeS004G012082P03AtanH2)) = q11EdgeS004G012082P03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G012082P03AtanDown ^ 2) 1 4 q11EdgeS004G012082P03AtanH2 q11EdgeS004G012082P03AtanH1 q11EdgeS004G012082P03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_d4c604fd421fc8ab : q11EdgeS004G012082P03AtanH0 = N3.frac (993634954888327548689747055844357457644061403926766837263937965833840376680408753433308227173777603336772062294017590117277) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G012082P03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G012082P03AtanH0_exact : hsum (-q11EdgeS004G012082P03AtanDown ^ 2) 0 6 = q11EdgeS004G012082P03AtanH0 := by
  have hBridge1 : q11EdgeS004G012082P03AtanDown = N3.frac (-44044188129) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-44044188129 : Int) * (-44044188129 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1939890507942744520641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G012082P03AtanDown * q11EdgeS004G012082P03AtanDown) = N3.frac (1939890507942744520641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G012082P03AtanDown ^ 2) = (q11EdgeS004G012082P03AtanDown * q11EdgeS004G012082P03AtanDown) := pow_two q11EdgeS004G012082P03AtanDown
  have hBridge8 : (q11EdgeS004G012082P03AtanDown ^ 2) = N3.frac (1939890507942744520641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G012082P03AtanDown ^ 2)) = N3.frac (-1939890507942744520641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1939890507942744520641) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G012082P03AtanH0 = N3.frac (993634954888327548689747055844357457644061403926766837263937965833840376680408753433308227173777603336772062294017590117277) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_d4c604fd421fc8ab
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G012082P03AtanH1 = N3.frac (821564165024417982995835022644869997862782258225533021319264435926499950731019295902393223877744489) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_af06a8f42df2c833
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-1939890507942744520641 : Int) * (821564165024417982995835022644869997862782258225533021319264435926499950731019295902393223877744489 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-531248175132258327781825376802113972875326312484215175865886434308957796075106499105233839075461766050658915490194832483 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G012082P03AtanDown ^ 2)) * q11EdgeS004G012082P03AtanH1) = N3.frac (-531248175132258327781825376802113972875326312484215175865886434308957796075106499105233839075461766050658915490194832483) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-531248175132258327781825376802113972875326312484215175865886434308957796075106499105233839075461766050658915490194832483 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (993634954888327548689747055844357457644061403926766837263937965833840376680408753433308227173777603336772062294017590117277 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G012082P03AtanDown ^ 2)) * q11EdgeS004G012082P03AtanH1)) = N3.frac (993634954888327548689747055844357457644061403926766837263937965833840376680408753433308227173777603336772062294017590117277) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (993634954888327548689747055844357457644061403926766837263937965833840376680408753433308227173777603336772062294017590117277 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (993634954888327548689747055844357457644061403926766837263937965833840376680408753433308227173777603336772062294017590117277 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G012082P03AtanDown ^ 2)) * q11EdgeS004G012082P03AtanH1)) = q11EdgeS004G012082P03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G012082P03AtanDown ^ 2) 0 5 q11EdgeS004G012082P03AtanH1 q11EdgeS004G012082P03AtanH0 q11EdgeS004G012082P03AtanH1_exact hBridge33
theorem q11EdgeS004G012082P03AtanP0_exact : (q11EdgeS004G012082P03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G012082P03AtanP0 := by
  have hBridge1 : q11EdgeS004G012082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G012082P03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_5a4726598219e8f1 : q11EdgeS004G012082P03AtanP1 = N3.frac (1939890507942744520641) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G012082P03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G012082P03AtanP1_exact : (q11EdgeS004G012082P03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G012082P03AtanP1 := by
  have hBridge1 : q11EdgeS004G012082P03AtanP1 = N3.frac (1939890507942744520641) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_5a4726598219e8f1
  have hBridge2 : q11EdgeS004G012082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G012082P03AtanDown = N3.frac (-44044188129) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-44044188129 : Int) * (-44044188129 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1939890507942744520641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G012082P03AtanDown * q11EdgeS004G012082P03AtanDown) = N3.frac (1939890507942744520641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G012082P03AtanDown ^ 2) = (q11EdgeS004G012082P03AtanDown * q11EdgeS004G012082P03AtanDown) := pow_two q11EdgeS004G012082P03AtanDown
  have hBridge10 : (q11EdgeS004G012082P03AtanDown ^ 2) = N3.frac (1939890507942744520641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1939890507942744520641 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1939890507942744520641 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G012082P03AtanP0 * (q11EdgeS004G012082P03AtanDown ^ 2)) = N3.frac (1939890507942744520641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1939890507942744520641 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (1939890507942744520641 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G012082P03AtanP0 * (q11EdgeS004G012082P03AtanDown ^ 2)) = q11EdgeS004G012082P03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G012082P03AtanDown ^ 2) 0 q11EdgeS004G012082P03AtanP0 q11EdgeS004G012082P03AtanP1 q11EdgeS004G012082P03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_0f5a1277a593dc6e : q11EdgeS004G012082P03AtanP2 = N3.frac (3763175182806359342124250141172628875050881) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G012082P03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G012082P03AtanP2_exact : (q11EdgeS004G012082P03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G012082P03AtanP2 := by
  have hBridge1 : q11EdgeS004G012082P03AtanP2 = N3.frac (3763175182806359342124250141172628875050881) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_0f5a1277a593dc6e
  have hBridge2 : q11EdgeS004G012082P03AtanP1 = N3.frac (1939890507942744520641) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_5a4726598219e8f1
  have hBridge3 : q11EdgeS004G012082P03AtanDown = N3.frac (-44044188129) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-44044188129 : Int) * (-44044188129 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1939890507942744520641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G012082P03AtanDown * q11EdgeS004G012082P03AtanDown) = N3.frac (1939890507942744520641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G012082P03AtanDown ^ 2) = (q11EdgeS004G012082P03AtanDown * q11EdgeS004G012082P03AtanDown) := pow_two q11EdgeS004G012082P03AtanDown
  have hBridge10 : (q11EdgeS004G012082P03AtanDown ^ 2) = N3.frac (1939890507942744520641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1939890507942744520641 : Int) * (1939890507942744520641 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (3763175182806359342124250141172628875050881 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G012082P03AtanP1 * (q11EdgeS004G012082P03AtanDown ^ 2)) = N3.frac (3763175182806359342124250141172628875050881) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3763175182806359342124250141172628875050881 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (3763175182806359342124250141172628875050881 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G012082P03AtanP1 * (q11EdgeS004G012082P03AtanDown ^ 2)) = q11EdgeS004G012082P03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G012082P03AtanDown ^ 2) 1 q11EdgeS004G012082P03AtanP1 q11EdgeS004G012082P03AtanP2 q11EdgeS004G012082P03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_f9ccf3baa2b2faca : q11EdgeS004G012082P03AtanP3 = N3.frac (7300147816851758890820486846471510920946659780326304892829734721) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G012082P03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G012082P03AtanP3_exact : (q11EdgeS004G012082P03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G012082P03AtanP3 := by
  have hBridge1 : q11EdgeS004G012082P03AtanP3 = N3.frac (7300147816851758890820486846471510920946659780326304892829734721) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f9ccf3baa2b2faca
  have hBridge2 : q11EdgeS004G012082P03AtanP2 = N3.frac (3763175182806359342124250141172628875050881) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_0f5a1277a593dc6e
  have hBridge3 : q11EdgeS004G012082P03AtanDown = N3.frac (-44044188129) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-44044188129 : Int) * (-44044188129 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1939890507942744520641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G012082P03AtanDown * q11EdgeS004G012082P03AtanDown) = N3.frac (1939890507942744520641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G012082P03AtanDown ^ 2) = (q11EdgeS004G012082P03AtanDown * q11EdgeS004G012082P03AtanDown) := pow_two q11EdgeS004G012082P03AtanDown
  have hBridge10 : (q11EdgeS004G012082P03AtanDown ^ 2) = N3.frac (1939890507942744520641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3763175182806359342124250141172628875050881 : Int) * (1939890507942744520641 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (7300147816851758890820486846471510920946659780326304892829734721 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G012082P03AtanP2 * (q11EdgeS004G012082P03AtanDown ^ 2)) = N3.frac (7300147816851758890820486846471510920946659780326304892829734721) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7300147816851758890820486846471510920946659780326304892829734721 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (7300147816851758890820486846471510920946659780326304892829734721 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G012082P03AtanP2 * (q11EdgeS004G012082P03AtanDown ^ 2)) = q11EdgeS004G012082P03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G012082P03AtanDown ^ 2) 2 q11EdgeS004G012082P03AtanP2 q11EdgeS004G012082P03AtanP3 q11EdgeS004G012082P03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_a1dbf3680b1db3da : q11EdgeS004G012082P03AtanP4 = N3.frac (14161487456489676052761865971872720208750283086644559444521891421349774684580338876161) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G012082P03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G012082P03AtanP4_exact : (q11EdgeS004G012082P03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G012082P03AtanP4 := by
  have hBridge1 : q11EdgeS004G012082P03AtanP4 = N3.frac (14161487456489676052761865971872720208750283086644559444521891421349774684580338876161) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_a1dbf3680b1db3da
  have hBridge2 : q11EdgeS004G012082P03AtanP3 = N3.frac (7300147816851758890820486846471510920946659780326304892829734721) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f9ccf3baa2b2faca
  have hBridge3 : q11EdgeS004G012082P03AtanDown = N3.frac (-44044188129) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-44044188129 : Int) * (-44044188129 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1939890507942744520641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G012082P03AtanDown * q11EdgeS004G012082P03AtanDown) = N3.frac (1939890507942744520641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G012082P03AtanDown ^ 2) = (q11EdgeS004G012082P03AtanDown * q11EdgeS004G012082P03AtanDown) := pow_two q11EdgeS004G012082P03AtanDown
  have hBridge10 : (q11EdgeS004G012082P03AtanDown ^ 2) = N3.frac (1939890507942744520641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7300147816851758890820486846471510920946659780326304892829734721 : Int) * (1939890507942744520641 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (14161487456489676052761865971872720208750283086644559444521891421349774684580338876161 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G012082P03AtanP3 * (q11EdgeS004G012082P03AtanDown ^ 2)) = N3.frac (14161487456489676052761865971872720208750283086644559444521891421349774684580338876161) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (14161487456489676052761865971872720208750283086644559444521891421349774684580338876161 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (14161487456489676052761865971872720208750283086644559444521891421349774684580338876161 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G012082P03AtanP3 * (q11EdgeS004G012082P03AtanDown ^ 2)) = q11EdgeS004G012082P03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G012082P03AtanDown ^ 2) 3 q11EdgeS004G012082P03AtanP3 q11EdgeS004G012082P03AtanP4 q11EdgeS004G012082P03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_4d3e4220278eaedc : q11EdgeS004G012082P03AtanP5 = N3.frac (27471735095194562821989868925368581304999569695607438431816985384637584798657362152915821051686738607339201) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G012082P03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G012082P03AtanP5_exact : (q11EdgeS004G012082P03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G012082P03AtanP5 := by
  have hBridge1 : q11EdgeS004G012082P03AtanP5 = N3.frac (27471735095194562821989868925368581304999569695607438431816985384637584798657362152915821051686738607339201) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_4d3e4220278eaedc
  have hBridge2 : q11EdgeS004G012082P03AtanP4 = N3.frac (14161487456489676052761865971872720208750283086644559444521891421349774684580338876161) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_a1dbf3680b1db3da
  have hBridge3 : q11EdgeS004G012082P03AtanDown = N3.frac (-44044188129) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-44044188129 : Int) * (-44044188129 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1939890507942744520641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G012082P03AtanDown * q11EdgeS004G012082P03AtanDown) = N3.frac (1939890507942744520641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G012082P03AtanDown ^ 2) = (q11EdgeS004G012082P03AtanDown * q11EdgeS004G012082P03AtanDown) := pow_two q11EdgeS004G012082P03AtanDown
  have hBridge10 : (q11EdgeS004G012082P03AtanDown ^ 2) = N3.frac (1939890507942744520641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (14161487456489676052761865971872720208750283086644559444521891421349774684580338876161 : Int) * (1939890507942744520641 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (27471735095194562821989868925368581304999569695607438431816985384637584798657362152915821051686738607339201 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G012082P03AtanP4 * (q11EdgeS004G012082P03AtanDown ^ 2)) = N3.frac (27471735095194562821989868925368581304999569695607438431816985384637584798657362152915821051686738607339201) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (27471735095194562821989868925368581304999569695607438431816985384637584798657362152915821051686738607339201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (27471735095194562821989868925368581304999569695607438431816985384637584798657362152915821051686738607339201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G012082P03AtanP4 * (q11EdgeS004G012082P03AtanDown ^ 2)) = q11EdgeS004G012082P03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G012082P03AtanDown ^ 2) 4 q11EdgeS004G012082P03AtanP4 q11EdgeS004G012082P03AtanP5 q11EdgeS004G012082P03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_5c36a00b1ff83506 : q11EdgeS004G012082P03AtanP6 = N3.frac (53292158147885501469889012208743201543431361878217802961865441536733419035404786072624707011534022019965067421737569971232947841) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G012082P03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G012082P03AtanP6_exact : (q11EdgeS004G012082P03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G012082P03AtanP6 := by
  have hBridge1 : q11EdgeS004G012082P03AtanP6 = N3.frac (53292158147885501469889012208743201543431361878217802961865441536733419035404786072624707011534022019965067421737569971232947841) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_5c36a00b1ff83506
  have hBridge2 : q11EdgeS004G012082P03AtanP5 = N3.frac (27471735095194562821989868925368581304999569695607438431816985384637584798657362152915821051686738607339201) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_4d3e4220278eaedc
  have hBridge3 : q11EdgeS004G012082P03AtanDown = N3.frac (-44044188129) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-44044188129 : Int) * (-44044188129 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1939890507942744520641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G012082P03AtanDown * q11EdgeS004G012082P03AtanDown) = N3.frac (1939890507942744520641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G012082P03AtanDown ^ 2) = (q11EdgeS004G012082P03AtanDown * q11EdgeS004G012082P03AtanDown) := pow_two q11EdgeS004G012082P03AtanDown
  have hBridge10 : (q11EdgeS004G012082P03AtanDown ^ 2) = N3.frac (1939890507942744520641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (27471735095194562821989868925368581304999569695607438431816985384637584798657362152915821051686738607339201 : Int) * (1939890507942744520641 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (53292158147885501469889012208743201543431361878217802961865441536733419035404786072624707011534022019965067421737569971232947841 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G012082P03AtanP5 * (q11EdgeS004G012082P03AtanDown ^ 2)) = N3.frac (53292158147885501469889012208743201543431361878217802961865441536733419035404786072624707011534022019965067421737569971232947841) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (53292158147885501469889012208743201543431361878217802961865441536733419035404786072624707011534022019965067421737569971232947841 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (53292158147885501469889012208743201543431361878217802961865441536733419035404786072624707011534022019965067421737569971232947841 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G012082P03AtanP5 * (q11EdgeS004G012082P03AtanDown ^ 2)) = q11EdgeS004G012082P03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G012082P03AtanDown ^ 2) 5 q11EdgeS004G012082P03AtanP5 q11EdgeS004G012082P03AtanP6 q11EdgeS004G012082P03AtanP5_exact hBridge19
def q11EdgeS004G012082P03AtanSeries : QI := ⟨((-687794146606649250971688894240062117633755485629814099403191678896693271654633710866235936323828229560988172991800587869827898971255377517153467754818148006369 : Rat) / (5005 * 2 ^ 520)), ((-687794146591024897670005776887262516174341472766207557379089866879207341386828437046239078865222353238900523305423078256410340704656203171059123836828913468959 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS004G012082P03AtanShifted : QI := ⟨((694015552943377454762763491213756459632753021495565313980657220540127509491983195719101272143070294690567333403185236817479282407433044789694623313449914103043083200415962607 : Rat) / (477313995361328125 * 2 ^ 520)), ((138803110588973501841965812284981448868368006559193547730944344152582969398221447619822159474601350476209405462129906243295665790222577646776591015781385359643478519542545309 : Rat) / (95462799072265625 * 2 ^ 520))⟩
def q11EdgeS004G012082P03AtanPositive : QI := ⟨((375894066710148652157433490556471850174508278194849264666561929773475189583660811327035750474285035112383412893377940299153872331104802251159048361521168954656186363394032739 : Rat) / (95462799072265625 * 2 ^ 520)), ((1879470333552233315242424682989770130611336409490959814885296295810386055053110035663848852426864331325992141780399571048038502126233073777684139757568935664571195854559341073 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS004G012082P03AtanValue : QI := ⟨((630671770661 : Rat) / 549755813888), ((315335885331 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_93e9a517fe7f70c4 : q11EdgeS004G012082P03AtanSeries.lo = N3.frac (-687794146606649250971688894240062117633755485629814099403191678896693271654633710866235936323828229560988172991800587869827898971255377517153467754818148006369) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G012082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_fde5154779a93821 : q11EdgeS004G012082P03AtanSeries.hi = N3.frac (-687794146591024897670005776887262516174341472766207557379089866879207341386828437046239078865222353238900523305423078256410340704656203171059123836828913468959) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G012082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G012082P03AtanSeries_exact : atser q11EdgeS004G012082P03AtanRatio = q11EdgeS004G012082P03AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G012082P03AtanRatio q11EdgeS004G012082P03AtanDown q11EdgeS004G012082P03AtanUp q11EdgeS004G012082P03AtanH0 q11EdgeS004G012082P03AtanP6 q11EdgeS004G012082P03AtanSeries
    q11EdgeS004G012082P03AtanDown_exact q11EdgeS004G012082P03AtanUp_exact q11EdgeS004G012082P03AtanH0_exact q11EdgeS004G012082P03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G012082P03AtanDown = N3.frac (-44044188129) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G012082P03AtanUp = N3.frac (-1376380879) (34359738368) := rfl
  have hBridge6 : q11EdgeS004G012082P03AtanH0 = N3.frac (993634954888327548689747055844357457644061403926766837263937965833840376680408753433308227173777603336772062294017590117277) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_d4c604fd421fc8ab
  have hBridge7 : q11EdgeS004G012082P03AtanP6 = N3.frac (53292158147885501469889012208743201543431361878217802961865441536733419035404786072624707011534022019965067421737569971232947841) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_5c36a00b1ff83506
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-44044188129 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 44044188128 rfl
  have hBridge11 : q11EdgeS004G012082P03AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (-44044188129 : Int) * (993634954888327548689747055844357457644061403926766837263937965833840376680408753433308227173777603336772062294017590117277 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (-43763844884651926740664626781032748807599189594178377919171211394571239905068147644835002212485330736971526855269018050360559361204733 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G012082P03AtanDown * q11EdgeS004G012082P03AtanH0) = N3.frac (-43763844884651926740664626781032748807599189594178377919171211394571239905068147644835002212485330736971526855269018050360559361204733) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS004G012082P03AtanDown) = N3.frac (44044188129) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-44044188129) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (44044188129 : Int) * (53292158147885501469889012208743201543431361878217802961865441536733419035404786072624707011534022019965067421737569971232947841 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (2347209839265889230291297682471863387428654066762903700889454919827537572116758109449681652429509838731370023531178515880285072792248379489 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS004G012082P03AtanDown) * q11EdgeS004G012082P03AtanP6) = N3.frac (2347209839265889230291297682471863387428654066762903700889454919827537572116758109449681652429509838731370023531178515880285072792248379489) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2347209839265889230291297682471863387428654066762903700889454919827537572116758109449681652429509838731370023531178515880285072792248379489 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (2347209839265889230291297682471863387428654066762903700889454919827537572116758109449681652429509838731370023531178515880285072792248379489 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS004G012082P03AtanDown) * q11EdgeS004G012082P03AtanP6) / (13 : Rat)) = N3.frac (2347209839265889230291297682471863387428654066762903700889454919827537572116758109449681652429509838731370023531178515880285072792248379489) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt33 : ((-43763844884651926740664626781032748807599189594178377919171211394571239905068147644835002212485330736971526855269018050360559361204733 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (2347209839265889230291297682471863387428654066762903700889454919827537572116758109449681652429509838731370023531178515880285072792248379489 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (-687794146606649250971688894240062117633755485629814099403191678896693271654633710866235936323828229560988172991800587869827898971255377517153467754818148006369 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS004G012082P03AtanDown * q11EdgeS004G012082P03AtanH0) - (((-q11EdgeS004G012082P03AtanDown) * q11EdgeS004G012082P03AtanP6) / (13 : Rat))) = N3.frac (-687794146606649250971688894240062117633755485629814099403191678896693271654633710866235936323828229560988172991800587869827898971255377517153467754818148006369) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt38 : ((-43763844884651926740664626781032748807599189594178377919171211394571239905068147644835002212485330736971526855269018050360559361204733 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (2347209839265889230291297682471863387428654066762903700889454919827537572116758109449681652429509838731370023531178515880285072792248379489 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (-687794146606649249164337318005327410309456270126479291083128047489257421969753422599032005793924485284733300621078012046672980852247920289333961704786895799839 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS004G012082P03AtanDown * q11EdgeS004G012082P03AtanH0) + (((-q11EdgeS004G012082P03AtanDown) * q11EdgeS004G012082P03AtanP6) / (13 : Rat))) = N3.frac (-687794146606649249164337318005327410309456270126479291083128047489257421969753422599032005793924485284733300621078012046672980852247920289333961704786895799839) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-1376380879 : Int) * 1099511627776 - (-44044188129 : Int) * 34359738368) * (1099511627776 : Int) = (1 : Int) * 34359738368 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS004G012082P03AtanUp - q11EdgeS004G012082P03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt48 : ((-687794146606649249164337318005327410309456270126479291083128047489257421969753422599032005793924485284733300621078012046672980852247920289333961704786895799839 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (-687794146591024897670005776887262516174341472766207557379089866879207341386828437046239078865222353238900523305423078256410340704656203171059123836828913468959 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS004G012082P03AtanDown * q11EdgeS004G012082P03AtanH0) + (((-q11EdgeS004G012082P03AtanDown) * q11EdgeS004G012082P03AtanP6) / (13 : Rat))) + (q11EdgeS004G012082P03AtanUp - q11EdgeS004G012082P03AtanDown)) = N3.frac (-687794146591024897670005776887262516174341472766207557379089866879207341386828437046239078865222353238900523305423078256410340704656203171059123836828913468959) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS004G012082P03AtanSeries.lo = N3.frac (-687794146606649250971688894240062117633755485629814099403191678896693271654633710866235936323828229560988172991800587869827898971255377517153467754818148006369) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_93e9a517fe7f70c4
  have hBridge53 : q11EdgeS004G012082P03AtanSeries.hi = N3.frac (-687794146591024897670005776887262516174341472766207557379089866879207341386828437046239078865222353238900523305423078256410340704656203171059123836828913468959) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fde5154779a93821
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt56 : (-687794146606649250971688894240062117633755485629814099403191678896693271654633710866235936323828229560988172991800587869827898971255377517153467754818148006369 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (-687794146606649250971688894240062117633755485629814099403191678896693271654633710866235936323828229560988172991800587869827898971255377517153467754818148006369 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS004G012082P03AtanDown * q11EdgeS004G012082P03AtanH0) - (((-q11EdgeS004G012082P03AtanDown) * q11EdgeS004G012082P03AtanP6) / (13 : Rat))) = q11EdgeS004G012082P03AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt60 : (-687794146591024897670005776887262516174341472766207557379089866879207341386828437046239078865222353238900523305423078256410340704656203171059123836828913468959 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (-687794146591024897670005776887262516174341472766207557379089866879207341386828437046239078865222353238900523305423078256410340704656203171059123836828913468959 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS004G012082P03AtanDown * q11EdgeS004G012082P03AtanH0) + (((-q11EdgeS004G012082P03AtanDown) * q11EdgeS004G012082P03AtanP6) / (13 : Rat))) + (q11EdgeS004G012082P03AtanUp - q11EdgeS004G012082P03AtanDown)) = q11EdgeS004G012082P03AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_152ff9167e12d5ba : q11EdgeS004G012082P03AtanShifted.lo = N3.frac (694015552943377454762763491213756459632753021495565313980657220540127509491983195719101272143070294690567333403185236817479282407433044789694623313449914103043083200415962607) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G012082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b0dde6367b6f5260 : q11EdgeS004G012082P03AtanShifted.hi = N3.frac (138803110588973501841965812284981448868368006559193547730944344152582969398221447619822159474601350476209405462129906243295665790222577646776591015781385359643478519542545309) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G012082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G012082P03AtanShifted_exact : atanS q11EdgeS004G012082P03AtanReduced = q11EdgeS004G012082P03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G012082P03AtanReduced q11EdgeS004G012082P03AtanRatio q11EdgeS004G012082P03AtanIndex q11EdgeS004G012082P03AtanSeries q11EdgeS004G012082P03AtanShifted
    q11EdgeS004G012082P03AtanIndex_exact q11EdgeS004G012082P03AtanRatio_exact q11EdgeS004G012082P03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G012082P03AtanSeries.lo = N3.frac (-687794146606649250971688894240062117633755485629814099403191678896693271654633710866235936323828229560988172991800587869827898971255377517153467754818148006369) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_93e9a517fe7f70c4
  have hBridge9 : q11EdgeS004G012082P03AtanSeries.hi = N3.frac (-687794146591024897670005776887262516174341472766207557379089866879207341386828437046239078865222353238900523305423078256410340704656203171059123836828913468959) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fde5154779a93821
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((463647609000806116214 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (-687794146606649250971688894240062117633755485629814099403191678896693271654633710866235936323828229560988172991800587869827898971255377517153467754818148006369 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (694015552943377454762763491213756459632753021495565313980657220540127509491983195719101272143070294690567333403185236817479282407433044789694623313449914103043083200415962607 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS004G012082P03AtanSeries.lo) = N3.frac (694015552943377454762763491213756459632753021495565313980657220540127509491983195719101272143070294690567333403185236817479282407433044789694623313449914103043083200415962607) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt17 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt18 : ((463647609000806116215 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (-687794146591024897670005776887262516174341472766207557379089866879207341386828437046239078865222353238900523305423078256410340704656203171059123836828913468959 : Int) * 1000000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (138803110588973501841965812284981448868368006559193547730944344152582969398221447619822159474601350476209405462129906243295665790222577646776591015781385359643478519542545309 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS004G012082P03AtanSeries.hi) = N3.frac (138803110588973501841965812284981448868368006559193547730944344152582969398221447619822159474601350476209405462129906243295665790222577646776591015781385359643478519542545309) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G012082P03AtanShifted.lo = N3.frac (694015552943377454762763491213756459632753021495565313980657220540127509491983195719101272143070294690567333403185236817479282407433044789694623313449914103043083200415962607) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_152ff9167e12d5ba
  have hBridge21 : q11EdgeS004G012082P03AtanShifted.hi = N3.frac (138803110588973501841965812284981448868368006559193547730944344152582969398221447619822159474601350476209405462129906243295665790222577646776591015781385359643478519542545309) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b0dde6367b6f5260
  have hInt22 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (694015552943377454762763491213756459632753021495565313980657220540127509491983195719101272143070294690567333403185236817479282407433044789694623313449914103043083200415962607 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (694015552943377454762763491213756459632753021495565313980657220540127509491983195719101272143070294690567333403185236817479282407433044789694623313449914103043083200415962607 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS004G012082P03AtanSeries.lo) = q11EdgeS004G012082P03AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt27 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt28 : (138803110588973501841965812284981448868368006559193547730944344152582969398221447619822159474601350476209405462129906243295665790222577646776591015781385359643478519542545309 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (138803110588973501841965812284981448868368006559193547730944344152582969398221447619822159474601350476209405462129906243295665790222577646776591015781385359643478519542545309 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS004G012082P03AtanSeries.hi) = q11EdgeS004G012082P03AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G012082P03AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_4ce28ed8851ab081 : q11EdgeS004G012082P03AtanPositive.lo = N3.frac (375894066710148652157433490556471850174508278194849264666561929773475189583660811327035750474285035112383412893377940299153872331104802251159048361521168954656186363394032739) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G012082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_449a00d0d650307c : q11EdgeS004G012082P03AtanPositive.hi = N3.frac (1879470333552233315242424682989770130611336409490959814885296295810386055053110035663848852426864331325992141780399571048038502126233073777684139757568935664571195854559341073) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G012082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G012082P03AtanPositive_exact : atanP q11EdgeS004G012082P03AtanMagnitude = q11EdgeS004G012082P03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G012082P03AtanMagnitude q11EdgeS004G012082P03AtanReduced q11EdgeS004G012082P03AtanShifted q11EdgeS004G012082P03AtanPositive
    q11EdgeS004G012082P03AtanReduced_exact q11EdgeS004G012082P03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G012082P03AtanMagnitude = N3.frac (2118806480463021288999) (955392645837500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (955392645837500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 955392645837499999999 rfl
  have hInt7 : (1 : Int) * 955392645837500000000 < (2118806480463021288999 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1163413834625521288998 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G012082P03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G012082P03AtanShifted.lo = N3.frac (694015552943377454762763491213756459632753021495565313980657220540127509491983195719101272143070294690567333403185236817479282407433044789694623313449914103043083200415962607) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_152ff9167e12d5ba
  have hBridge24 : q11EdgeS004G012082P03AtanShifted.hi = N3.frac (138803110588973501841965812284981448868368006559193547730944344152582969398221447619822159474601350476209405462129906243295665790222577646776591015781385359643478519542545309) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b0dde6367b6f5260
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt32 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) - (138803110588973501841965812284981448868368006559193547730944344152582969398221447619822159474601350476209405462129906243295665790222577646776591015781385359643478519542545309 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (375894066710148652157433490556471850174508278194849264666561929773475189583660811327035750474285035112383412893377940299153872331104802251159048361521168954656186363394032739 : Int) * 100000000000000000000 * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G012082P03AtanShifted.hi) = N3.frac (375894066710148652157433490556471850174508278194849264666561929773475189583660811327035750474285035112383412893377940299153872331104802251159048361521168954656186363394032739) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) - (694015552943377454762763491213756459632753021495565313980657220540127509491983195719101272143070294690567333403185236817479282407433044789694623313449914103043083200415962607 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (1879470333552233315242424682989770130611336409490959814885296295810386055053110035663848852426864331325992141780399571048038502126233073777684139757568935664571195854559341073 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G012082P03AtanShifted.lo) = N3.frac (1879470333552233315242424682989770130611336409490959814885296295810386055053110035663848852426864331325992141780399571048038502126233073777684139757568935664571195854559341073) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G012082P03AtanPositive.lo = N3.frac (375894066710148652157433490556471850174508278194849264666561929773475189583660811327035750474285035112383412893377940299153872331104802251159048361521168954656186363394032739) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4ce28ed8851ab081
  have hBridge46 : q11EdgeS004G012082P03AtanPositive.hi = N3.frac (1879470333552233315242424682989770130611336409490959814885296295810386055053110035663848852426864331325992141780399571048038502126233073777684139757568935664571195854559341073) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_449a00d0d650307c
  have hInt47 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (375894066710148652157433490556471850174508278194849264666561929773475189583660811327035750474285035112383412893377940299153872331104802251159048361521168954656186363394032739 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (375894066710148652157433490556471850174508278194849264666561929773475189583660811327035750474285035112383412893377940299153872331104802251159048361521168954656186363394032739 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G012082P03AtanShifted.hi) = q11EdgeS004G012082P03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (1879470333552233315242424682989770130611336409490959814885296295810386055053110035663848852426864331325992141780399571048038502126233073777684139757568935664571195854559341073 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (1879470333552233315242424682989770130611336409490959814885296295810386055053110035663848852426864331325992141780399571048038502126233073777684139757568935664571195854559341073 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G012082P03AtanShifted.lo) = q11EdgeS004G012082P03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G012082P03AtanValue_exact : atanI q11EdgeS004G012082P03AtanArgument = q11EdgeS004G012082P03AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G012082P03AtanArgument q11EdgeS004G012082P03AtanMagnitude q11EdgeS004G012082P03AtanPositive q11EdgeS004G012082P03AtanValue
    q11EdgeS004G012082P03AtanMagnitude_exact q11EdgeS004G012082P03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G012082P03AtanArgument = N3.frac (2118806480463021288999) (955392645837500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (955392645837500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 955392645837499999999 rfl
  have hInt7 : (0 : Int) * 955392645837500000000 ≤ (2118806480463021288999 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2118806480463021288999 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G012082P03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G012082P03AtanPositive.lo = N3.frac (375894066710148652157433490556471850174508278194849264666561929773475189583660811327035750474285035112383412893377940299153872331104802251159048361521168954656186363394032739) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4ce28ed8851ab081
  have hBridge10 : q11EdgeS004G012082P03AtanPositive.hi = N3.frac (1879470333552233315242424682989770130611336409490959814885296295810386055053110035663848852426864331325992141780399571048038502126233073777684139757568935664571195854559341073) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_449a00d0d650307c
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1261343541322 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) ≤ (375894066710148652157433490556471850174508278194849264666561929773475189583660811327035750474285035112383412893377940299153872331104802251159048361521168954656186363394032739 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 277096089986166706550592934137163748035529692085519488794066312931682914667965227651701868054273298436243212093029286693195986712560377401188680026413095643786796942925758464 rfl
  have hInt13 : (375894066710148652157433490556471850174508278194849264666561929773475189583660811327035750474285035112383412893377940299153872331104802251159048361521168954656186363394032739 : Int) * 1099511627776 < ((1261343541322 : Int)+1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 50570309864237094637727354515278927101356176723391296633211153014740078352142695292113468187549707694560544988139476414826660667682750443449505585283441956213203057074241535 rfl
  have hBridge14 : (rdn q11EdgeS004G012082P03AtanPositive.lo) = N3.frac (1261343541322) 1099511627776 := root129_rdn_cert (1261343541322 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((1261343541324 : Int)-1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) < (1879470333552233315242424682989770130611336409490959814885296295810386055053110035663848852426864331325992141780399571048038502126233073777684139757568935664571195854559341073 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1385480650253572672954857707478293870604931275078062037647201435936973075989667607996126655747652741577483022316165571327586879018604062969419937076379663089444454360204443647 rfl
  have hInt17 : (1879470333552233315242424682989770130611336409490959814885296295810386055053110035663848852426864331325992141780399571048038502126233073777684139757568935664571195854559341073 : Int) * 1099511627776 ≤ (1261343541324 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 252851348998446332986743735783919505079498068966491889489185893795141889110872006722950025461462289076535763089678244212526357882611576253770990982103024910555545639795556352 rfl
  have hBridge18 : (rup q11EdgeS004G012082P03AtanPositive.hi) = N3.frac (1261343541324) 1099511627776 := root129_rup_cert (1261343541324 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G012082P03AtanValue.lo = N3.frac (630671770661) (549755813888) := rfl
  have hBridge20 : q11EdgeS004G012082P03AtanValue.hi = N3.frac (315335885331) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1261343541322 : Int) * 549755813888 = (630671770661 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G012082P03AtanPositive.lo) = q11EdgeS004G012082P03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1261343541324 : Int) * 274877906944 = (315335885331 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G012082P03AtanPositive.hi) = q11EdgeS004G012082P03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G012082P03 : EV := ⟨⟨((26757227025 : Rat) / 549755813888), ((53514454619 : Rat) / 1099511627776)⟩, ⟨((1131692556837 : Rat) / 2199023255552), ((282923139395 : Rat) / 549755813888)⟩, ⟨((630671770661 : Rat) / 549755813888), ((315335885331 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS004G012082P03AtU_exact : edge q11EdgeS004G012082P03U q11EdgeS004G012082Y = q11EdgeS004G012082P03 := by
  refine q11Edge082_exact q11EdgeS004G012082P03U q11EdgeS004G012082Y q11EdgeS004G012082P03LogArgument q11EdgeS004G012082P03AtanArgument q11EdgeS004G012082P03LogValue q11EdgeS004G012082P03AtanValue q11EdgeS004G012082P03
    q11EdgeS004G012082P03LogArgument_exact q11EdgeS004G012082P03AtanArgument_exact q11EdgeS004G012082P03LogValue_exact q11EdgeS004G012082P03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G012082P03U = N3.frac (2118806480463021288999) (1389246026234492661250) := rfl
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
  have hInt17 : 0 < (1389246026234492661250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1389246026234492661249 rfl
  have hInt18 : (0 : Int) * 1389246026234492661250 ≤ (2118806480463021288999 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2118806480463021288999 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G012082P03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1111396820987594129 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1111396820987594128 rfl
  have hInt22 : (0 : Int) * 1111396820987594129 ≤ (764314116670000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 764314116670000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G012082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G012082P03LogValue.lo = N3.frac (1131692556837) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G012082P03LogValue.hi = N3.frac (282923139395) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1131692556837 : Int) * (2199023255552 : Int) = (1131692556837 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G012082P03LogValue.lo) = N3.frac (1131692556837) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (282923139395 : Int) * (549755813888 : Int) = (282923139395 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G012082P03LogValue.hi) = N3.frac (282923139395) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G012082P03AtanValue.lo = N3.frac (630671770661) (549755813888) := rfl
  have hBridge37 : q11EdgeS004G012082P03AtanValue.hi = N3.frac (315335885331) (274877906944) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1131692556837 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1067330698715 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G012082P03LogValue.lo) - (1 : Rat)) = N3.frac (-1067330698715) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1389246026234492661250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (610996863874570650339405463552000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (2118806480463021288999 : Int) * (-1067330698715 : Int) * (610996863874570650339405463552000 : Int) = (-452293440246893301821444522587257 : Int) * 1389246026234492661250 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G012082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G012082P03LogValue.lo) - (1 : Rat))) = N3.frac (-452293440246893301821444522587257) (610996863874570650339405463552000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1111396820987594129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4773412999020083205776605184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (764314116670000000 : Int) * (630671770661 : Int) * (4773412999020083205776605184 : Int) = (3765869822667711226709921875 : Int) * 1111396820987594129 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS004G012082Y * q11EdgeS004G012082P03AtanValue.lo) = N3.frac (3765869822667711226709921875) (4773412999020083205776605184) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (610996863874570650339405463552000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4773412999020083205776605184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (610996863874570650339405463552000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-452293440246893301821444522587257 : Int) * 4773412999020083205776605184 + (3765869822667711226709921875 : Int) * 610996863874570650339405463552000) * (610996863874570650339405463552000 : Int) = (29737897054573735197425477412743 : Int) * 610996863874570650339405463552000 * 4773412999020083205776605184 := rfl
  have hBridge57 : ((q11EdgeS004G012082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G012082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS004G012082Y * q11EdgeS004G012082P03AtanValue.lo)) = N3.frac (29737897054573735197425477412743) (610996863874570650339405463552000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((282923139395 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-266832674493 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G012082P03LogValue.hi) - (1 : Rat)) = N3.frac (-266832674493) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1389246026234492661250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (763746079843213312924256829440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (2118806480463021288999 : Int) * (-266832674493 : Int) * (763746079843213312924256829440000 : Int) = (-565366799915048323530799448802507 : Int) * 1389246026234492661250 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS004G012082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G012082P03LogValue.hi) - (1 : Rat))) = N3.frac (-565366799915048323530799448802507) (763746079843213312924256829440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1111396820987594129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2386706499510041602888302592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (764314116670000000 : Int) * (315335885331 : Int) * (2386706499510041602888302592 : Int) = (1882934911336841215373203125 : Int) * 1111396820987594129 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS004G012082Y * q11EdgeS004G012082P03AtanValue.hi) = N3.frac (1882934911336841215373203125) (2386706499510041602888302592) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (763746079843213312924256829440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2386706499510041602888302592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (763746079843213312924256829440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-565366799915048323530799448802507 : Int) * 2386706499510041602888302592 + (1882934911336841215373203125 : Int) * 763746079843213312924256829440000) * (763746079843213312924256829440000 : Int) = (37172371712740865388625551197493 : Int) * 763746079843213312924256829440000 * 2386706499510041602888302592 := rfl
  have hBridge77 : ((q11EdgeS004G012082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G012082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS004G012082Y * q11EdgeS004G012082P03AtanValue.hi)) = N3.frac (37172371712740865388625551197493) (763746079843213312924256829440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (610996863874570650339405463552000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (53514454050 : Int) * 610996863874570650339405463552000 ≤ (29737897054573735197425477412743 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 599667461670940810966523149549568 rfl
  have hInt80 : (29737897054573735197425477412743 : Int) * 1099511627776 < ((53514454050 : Int)+1) * 610996863874570650339405463552000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11329402203629839372882314002431 rfl
  have hBridge81 : (rdn ((q11EdgeS004G012082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G012082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS004G012082Y * q11EdgeS004G012082P03AtanValue.lo))) = N3.frac (53514454050) 1099511627776 := root129_rdn_cert (53514454050 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (763746079843213312924256829440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((53514454619 : Int)-1) * 763746079843213312924256829440000 < (37172371712740865388625551197493 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 725202592144003662057308126445567 rfl
  have hInt84 : (37172371712740865388625551197493 : Int) * 1099511627776 ≤ (53514454619 : Int) * 763746079843213312924256829440000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 38543487699209650866948702994432 rfl
  have hBridge85 : (rup ((q11EdgeS004G012082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G012082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS004G012082Y * q11EdgeS004G012082P03AtanValue.hi))) = N3.frac (53514454619) 1099511627776 := root129_rup_cert (53514454619 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G012082P03.g.lo = N3.frac (26757227025) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (53514454050 : Int) * 549755813888 = (26757227025 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G012082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G012082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS004G012082Y * q11EdgeS004G012082P03AtanValue.lo))) = q11EdgeS004G012082P03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G012082P03.g.hi = N3.frac (53514454619) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (53514454619 : Int) * 1099511627776 = (53514454619 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G012082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G012082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS004G012082Y * q11EdgeS004G012082P03AtanValue.hi))) = q11EdgeS004G012082P03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G012082P03.l.lo = N3.frac (1131692556837) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1131692556837 : Int) * 2199023255552 = (1131692556837 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G012082P03LogValue.lo) = q11EdgeS004G012082P03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G012082P03.l.hi = N3.frac (282923139395) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (282923139395 : Int) * 549755813888 = (282923139395 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G012082P03LogValue.hi) = q11EdgeS004G012082P03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G012082P03.a.lo = N3.frac (630671770661) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (630671770661 : Int) * 549755813888 = (630671770661 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS004G012082P03AtanValue.lo = q11EdgeS004G012082P03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G012082P03.a.hi = N3.frac (315335885331) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (315335885331 : Int) * 274877906944 = (315335885331 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS004G012082P03AtanValue.hi = q11EdgeS004G012082P03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G012082P03_exact : edge (q11EdgeS004G012082X - pinnedEdge 3) q11EdgeS004G012082Y = q11EdgeS004G012082P03 := by
  rw [q11EdgeS004G012082P03U_exact]
  exact q11EdgeS004G012082P03AtU_exact

end Li2Lean.P0.Q11Data
end
