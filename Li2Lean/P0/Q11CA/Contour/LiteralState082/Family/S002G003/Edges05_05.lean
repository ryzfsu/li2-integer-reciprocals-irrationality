/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G003.Coordinates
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
def q11EdgeS002G003082P05U : Rat := ((954489699870067349237 : Rat) / 627570522951553502500)
def q11EdgeS002G003082P05LogArgument : Rat := ((919475636789452322860577461534299724482169 : Rat) / 393844761277686341455160678120017506250000)
def q11EdgeS002G003082P05AtanArgument : Rat := ((954489699870067349237 : Rat) / 91788069112500000000)
theorem q11EdgeS002G003082P05U_exact : q11EdgeS002G003082X - pinnedEdge 5 = q11EdgeS002G003082P05U := by
  have hBridge1 : q11EdgeS002G003082X = N3.frac (3007227814905353327849) (1255141045903107005000) := rfl
  have hBridge2 : pinnedEdge 5 = N3.frac (28) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1255141045903107005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (627570522951553502500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3007227814905353327849 : Int) * 32 - (28 : Int) * 1255141045903107005000) * (627570522951553502500 : Int) = (954489699870067349237 : Int) * 1255141045903107005000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G003082X - pinnedEdge 5) = N3.frac (954489699870067349237) (627570522951553502500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G003082P05U = N3.frac (954489699870067349237) (627570522951553502500) := rfl
  have hInt9 : (627570522951553502500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (627570522951553502500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (954489699870067349237 : Int) * 627570522951553502500 = (954489699870067349237 : Int) * 627570522951553502500 := rfl
  have hBridge12 : (q11EdgeS002G003082X - pinnedEdge 5) = q11EdgeS002G003082P05U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G003082P05LogArgument_exact : q11EdgeS002G003082P05U ^ 2 + q11EdgeS002G003082Y ^ 2 = q11EdgeS002G003082P05LogArgument := by
  have hBridge1 : q11EdgeS002G003082P05U = N3.frac (954489699870067349237) (627570522951553502500) := rfl
  have hInt2 : (627570522951553502500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (627570522951553502500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (393844761277686341455160678120017506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (954489699870067349237 : Int) * (954489699870067349237 : Int) * (393844761277686341455160678120017506250000 : Int) = (911050587158051246322921211534299724482169 : Int) * 627570522951553502500 * 627570522951553502500 := rfl
  have hBridge6 : (q11EdgeS002G003082P05U * q11EdgeS002G003082P05U) = N3.frac (911050587158051246322921211534299724482169) (393844761277686341455160678120017506250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G003082P05U ^ 2) = (q11EdgeS002G003082P05U * q11EdgeS002G003082P05U) := pow_two q11EdgeS002G003082P05U
  have hBridge8 : (q11EdgeS002G003082P05U ^ 2) = N3.frac (911050587158051246322921211534299724482169) (393844761277686341455160678120017506250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G003082Y = N3.frac (36715227645000000) (251028209180621401) := rfl
  have hInt10 : (251028209180621401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (251028209180621401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (63015161804429814632825708499202801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (36715227645000000 : Int) * (36715227645000000 : Int) * (63015161804429814632825708499202801 : Int) = (1348007941024172246025000000000000 : Int) * 251028209180621401 * 251028209180621401 := rfl
  have hBridge14 : (q11EdgeS002G003082Y * q11EdgeS002G003082Y) = N3.frac (1348007941024172246025000000000000) (63015161804429814632825708499202801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G003082Y ^ 2) = (q11EdgeS002G003082Y * q11EdgeS002G003082Y) := pow_two q11EdgeS002G003082Y
  have hBridge16 : (q11EdgeS002G003082Y ^ 2) = N3.frac (1348007941024172246025000000000000) (63015161804429814632825708499202801) := hBridge15.trans hBridge14
  have hInt17 : (393844761277686341455160678120017506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (63015161804429814632825708499202801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (393844761277686341455160678120017506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((911050587158051246322921211534299724482169 : Int) * 63015161804429814632825708499202801 + (1348007941024172246025000000000000 : Int) * 393844761277686341455160678120017506250000) * (393844761277686341455160678120017506250000 : Int) = (919475636789452322860577461534299724482169 : Int) * 393844761277686341455160678120017506250000 * 63015161804429814632825708499202801 := rfl
  have hBridge21 : ((q11EdgeS002G003082P05U ^ 2) + (q11EdgeS002G003082Y ^ 2)) = N3.frac (919475636789452322860577461534299724482169) (393844761277686341455160678120017506250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G003082P05LogArgument = N3.frac (919475636789452322860577461534299724482169) (393844761277686341455160678120017506250000) := rfl
  have hInt23 : (393844761277686341455160678120017506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (393844761277686341455160678120017506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (919475636789452322860577461534299724482169 : Int) * 393844761277686341455160678120017506250000 = (919475636789452322860577461534299724482169 : Int) * 393844761277686341455160678120017506250000 := rfl
  have hBridge26 : ((q11EdgeS002G003082P05U ^ 2) + (q11EdgeS002G003082Y ^ 2)) = q11EdgeS002G003082P05LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G003082P05AtanArgument_exact : q11EdgeS002G003082P05U / q11EdgeS002G003082Y = q11EdgeS002G003082P05AtanArgument := by
  have hBridge1 : q11EdgeS002G003082P05U = N3.frac (954489699870067349237) (627570522951553502500) := rfl
  have hBridge2 : q11EdgeS002G003082Y = N3.frac (36715227645000000) (251028209180621401) := rfl
  have hInt3 : (627570522951553502500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (251028209180621401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (91788069112500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (36715227645000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (954489699870067349237 : Int) * 251028209180621401 * (91788069112500000000 : Int) = (954489699870067349237 : Int) * 627570522951553502500 * (36715227645000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G003082P05U / q11EdgeS002G003082Y) = N3.frac (954489699870067349237) (91788069112500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G003082P05AtanArgument = N3.frac (954489699870067349237) (91788069112500000000) := rfl
  have hInt10 : (91788069112500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (91788069112500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (954489699870067349237 : Int) * 91788069112500000000 = (954489699870067349237 : Int) * 91788069112500000000 := rfl
  have hBridge13 : (q11EdgeS002G003082P05U / q11EdgeS002G003082Y) = q11EdgeS002G003082P05AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G003082P05LogK : Int := 1
def q11EdgeS002G003082P05LogDown : Rat := ((1283467819689 : Rat) / 1099511627776)
def q11EdgeS002G003082P05LogUp : Rat := ((641733909845 : Rat) / 549755813888)
def q11EdgeS002G003082P05LogY : Rat := ((183956191913 : Rat) / 2382979447465)
theorem q11EdgeS002G003082P05LogK_exact : logRed q11EdgeS002G003082P05LogArgument = q11EdgeS002G003082P05LogK := by
  have hBridge1 : q11EdgeS002G003082P05LogArgument = N3.frac (919475636789452322860577461534299724482169) (393844761277686341455160678120017506250000) := rfl
  have hInt2 : (393844761277686341455160678120017506250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-185060399228381585349865909965664453114071 : Int) * 919475636789452322860577461534299724482169 + (432044666210638071113912151396841590018394 : Int) * 393844761277686341455160678120017506250000 = 1 := rfl
  have hBridge4 : q11EdgeS002G003082P05LogArgument.num = (919475636789452322860577461534299724482169 : Int) ∧ q11EdgeS002G003082P05LogArgument.den = (393844761277686341455160678120017506250000 : Nat) := N3.canonical hInt2 (-185060399228381585349865909965664453114071) (432044666210638071113912151396841590018394) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 139 ≤ 919475636789452322860577461534299724482169 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (919475636789452322860577461534299724482169 : Nat) < 2 ^ (139 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 919475636789452322860577461534299724482169 = 139 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 138 ≤ 393844761277686341455160678120017506250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (393844761277686341455160678120017506250000 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 393844761277686341455160678120017506250000 = 138 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (393844761277686341455160678120017506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (787689522555372682910321356240035012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (919475636789452322860577461534299724482169 : Int) * 1 * (787689522555372682910321356240035012500000 : Int) = (919475636789452322860577461534299724482169 : Int) * 393844761277686341455160678120017506250000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS002G003082P05LogArgument / pow2z (1 : Int)) = N3.frac (919475636789452322860577461534299724482169) (787689522555372682910321356240035012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (787689522555372682910321356240035012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 787689522555372682910321356240035012499999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (919475636789452322860577461534299724482169 : Int) * 3 ≤ (4 : Int) * 787689522555372682910321356240035012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 392331179853133763059553040357240876553493 rfl
  have hBridge42 : (q11EdgeS002G003082P05LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (787689522555372682910321356240035012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 787689522555372682910321356240035012499999 rfl
  have hInt45 : (2 : Int) * 787689522555372682910321356240035012500000 ≤ (919475636789452322860577461534299724482169 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1183047865257611602761089672122829148446507 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G003082P05LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (139 : Int) - 138 = 1 := rfl
  have he : (Nat.log2 q11EdgeS002G003082P05LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G003082P05LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 919475636789452322860577461534299724482169 : Int) - (Nat.log2 393844761277686341455160678120017506250000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G003082P05LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS002G003082P05LogDown_exact : rdn (q11EdgeS002G003082P05LogArgument / pow2z q11EdgeS002G003082P05LogK) = q11EdgeS002G003082P05LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G003082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS002G003082P05LogK]
  have hBridge8 : pow2z q11EdgeS002G003082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G003082P05LogArgument = N3.frac (919475636789452322860577461534299724482169) (393844761277686341455160678120017506250000) := rfl
  have hInt10 : (393844761277686341455160678120017506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (787689522555372682910321356240035012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (919475636789452322860577461534299724482169 : Int) * 1 * (787689522555372682910321356240035012500000 : Int) = (919475636789452322860577461534299724482169 : Int) * 393844761277686341455160678120017506250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS002G003082P05LogArgument / pow2z q11EdgeS002G003082P05LogK) = N3.frac (919475636789452322860577461534299724482169) (787689522555372682910321356240035012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (787689522555372682910321356240035012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1283467819689 : Int) * 787689522555372682910321356240035012500000 ≤ (919475636789452322860577461534299724482169 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 731308988237319223184724095261094764626144 rfl
  have hInt18 : (919475636789452322860577461534299724482169 : Int) * 1099511627776 < ((1283467819689 : Int)+1) * 787689522555372682910321356240035012500000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 56380534318053459725597260978940247873855 rfl
  have hBridge19 : (rdn (q11EdgeS002G003082P05LogArgument / pow2z q11EdgeS002G003082P05LogK)) = N3.frac (1283467819689) 1099511627776 := root129_rdn_cert (1283467819689 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G003082P05LogDown = N3.frac (1283467819689) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1283467819689 : Int) * 1099511627776 = (1283467819689 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G003082P05LogArgument / pow2z q11EdgeS002G003082P05LogK)) = q11EdgeS002G003082P05LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G003082P05LogUp_exact : rup (q11EdgeS002G003082P05LogArgument / pow2z q11EdgeS002G003082P05LogK) = q11EdgeS002G003082P05LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G003082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS002G003082P05LogK]
  have hBridge8 : pow2z q11EdgeS002G003082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G003082P05LogArgument = N3.frac (919475636789452322860577461534299724482169) (393844761277686341455160678120017506250000) := rfl
  have hInt10 : (393844761277686341455160678120017506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (787689522555372682910321356240035012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (919475636789452322860577461534299724482169 : Int) * 1 * (787689522555372682910321356240035012500000 : Int) = (919475636789452322860577461534299724482169 : Int) * 393844761277686341455160678120017506250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS002G003082P05LogArgument / pow2z q11EdgeS002G003082P05LogK) = N3.frac (919475636789452322860577461534299724482169) (787689522555372682910321356240035012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (787689522555372682910321356240035012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1283467819690 : Int)-1) * 787689522555372682910321356240035012500000 < (919475636789452322860577461534299724482169 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 731308988237319223184724095261094764626143 rfl
  have hInt18 : (919475636789452322860577461534299724482169 : Int) * 1099511627776 ≤ (1283467819690 : Int) * 787689522555372682910321356240035012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 56380534318053459725597260978940247873856 rfl
  have hBridge19 : (rup (q11EdgeS002G003082P05LogArgument / pow2z q11EdgeS002G003082P05LogK)) = N3.frac (1283467819690) 1099511627776 := root129_rup_cert (1283467819690 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G003082P05LogUp = N3.frac (641733909845) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1283467819690 : Int) * 549755813888 = (641733909845 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G003082P05LogArgument / pow2z q11EdgeS002G003082P05LogK)) = q11EdgeS002G003082P05LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G003082P05LogY_exact : logCoordinate q11EdgeS002G003082P05LogDown = q11EdgeS002G003082P05LogY := by
  have hBridge1 : q11EdgeS002G003082P05LogDown = N3.frac (1283467819689) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1283467819689 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (183956191913 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G003082P05LogDown - (1 : Rat)) = N3.frac (183956191913) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1283467819689 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2382979447465 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G003082P05LogDown + (1 : Rat)) = N3.frac (2382979447465) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2382979447465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2382979447465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (183956191913 : Int) * 1099511627776 * (2382979447465 : Int) = (183956191913 : Int) * 1099511627776 * (2382979447465 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G003082P05LogDown - (1 : Rat)) / (q11EdgeS002G003082P05LogDown + (1 : Rat))) = N3.frac (183956191913) (2382979447465) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G003082P05LogDown = ((q11EdgeS002G003082P05LogDown - (1 : Rat)) / (q11EdgeS002G003082P05LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G003082P05LogDown = N3.frac (183956191913) (2382979447465) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G003082P05LogY = N3.frac (183956191913) (2382979447465) := rfl
  have hInt23 : (2382979447465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2382979447465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (183956191913 : Int) * 2382979447465 = (183956191913 : Int) * 2382979447465 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G003082P05LogDown = q11EdgeS002G003082P05LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G003082P05LogH0 : Rat := ((4100162983964804089752859520189866240804773947814123130276114833377768359856223975952103707336753591836075104077143259926090812 : Rat) / 4092005431950870745507942737470244039013598795203863168603887995249135178153138844857062975130486878531159460198300317939453125)
def q11EdgeS002G003082P05LogH1 : Rat := ((241063262724455728967654444402244714006893332231896332607976925214686300163131787206470849562245580423 : Rat) / 720602240600407982889410170975746360083018107711595593532933603744956854453256801020161385282458203125)
def q11EdgeS002G003082P05LogH2 : Rat := ((25488147233667117574890139386299874000550793095428273361821185198479716135392 : Rat) / 126898069368096254930144229076289802017973918977927906765515664127838964953125)
def q11EdgeS002G003082P05LogH3 : Rat := ((3207261914223645302906260868627675860420792822785743 : Rat) / 22346752621714026844125492459669279506982127576183125)
def q11EdgeS002G003082P05LogH4 : Rat := ((62769060442334756023584596 : Rat) / 562180513657019072797696275)
def q11EdgeS002G003082P05LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G003082P05LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G003082P05LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G003082P05LogP1 : Rat := ((33839880543132486599569 : Rat) / 5678591047040596694926225)
def q11EdgeS002G003082P05LogP2 : Rat := ((1145137515173476636254944023270999356550985761 : Rat) / 32246396279529620265693351312654082982658192750625)
def q11EdgeS002G003082P05LogP3 : Rat := ((38751316718930014668292996701319516178522837350455775330449827737009 : Rat) / 183114097212260108124306246863333047644984010069160038622677726014197640625)
def q11EdgeS002G003082P05LogP4 : Rat := ((1311339928657684433333185153871638908570503434770710836056840072301161315095925140824749121 : Rat) / 1039830073016461735771154647872649870249665379093211534679557869761842502818552382424475303437890625)
def q11EdgeS002G003082P05LogP5 : Rat := ((44375586537215918531012544589911112999097062600117587778126331482592933800601326319106750021540301174198811728849 : Rat) / 5904769743074849560617521987691549839846462907942082494377904755049257111332090685219427092540385106105569206635353994140625)
def q11EdgeS002G003082P05LogP6 : Rat := ((1501664547450824877451680182471563772580818376195386631356377750558039795404485112320203512405336265298999214643059205368922638068266081 : Rat) / 33530772597861045101663757792618805643561958041941096459177662776297111354468546886500704904040740448911765889221357704482872658082010499316650390625)
theorem q11EdgeS002G003082P05LogH6_exact : hsum (q11EdgeS002G003082P05LogY ^ 2) 6 0 = q11EdgeS002G003082P05LogH6 := by
  have hBridge1 : q11EdgeS002G003082P05LogY = N3.frac (183956191913) (2382979447465) := rfl
  have hInt2 : (2382979447465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2382979447465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5678591047040596694926225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (183956191913 : Int) * (183956191913 : Int) * (5678591047040596694926225 : Int) = (33839880543132486599569 : Int) * 2382979447465 * 2382979447465 := rfl
  have hBridge6 : (q11EdgeS002G003082P05LogY * q11EdgeS002G003082P05LogY) = N3.frac (33839880543132486599569) (5678591047040596694926225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G003082P05LogY ^ 2) = (q11EdgeS002G003082P05LogY * q11EdgeS002G003082P05LogY) := pow_two q11EdgeS002G003082P05LogY
  have hBridge8 : (q11EdgeS002G003082P05LogY ^ 2) = N3.frac (33839880543132486599569) (5678591047040596694926225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G003082P05LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G003082P05LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G003082P05LogH5_exact : hsum (q11EdgeS002G003082P05LogY ^ 2) 5 1 = q11EdgeS002G003082P05LogH5 := by
  have hBridge1 : q11EdgeS002G003082P05LogY = N3.frac (183956191913) (2382979447465) := rfl
  have hInt2 : (2382979447465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2382979447465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5678591047040596694926225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (183956191913 : Int) * (183956191913 : Int) * (5678591047040596694926225 : Int) = (33839880543132486599569 : Int) * 2382979447465 * 2382979447465 := rfl
  have hBridge6 : (q11EdgeS002G003082P05LogY * q11EdgeS002G003082P05LogY) = N3.frac (33839880543132486599569) (5678591047040596694926225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G003082P05LogY ^ 2) = (q11EdgeS002G003082P05LogY * q11EdgeS002G003082P05LogY) := pow_two q11EdgeS002G003082P05LogY
  have hBridge8 : (q11EdgeS002G003082P05LogY ^ 2) = N3.frac (33839880543132486599569) (5678591047040596694926225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G003082P05LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G003082P05LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5678591047040596694926225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (33839880543132486599569 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5678591047040596694926225 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G003082P05LogY ^ 2) * q11EdgeS002G003082P05LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G003082P05LogY ^ 2) * q11EdgeS002G003082P05LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G003082P05LogY ^ 2) * q11EdgeS002G003082P05LogH6)) = q11EdgeS002G003082P05LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G003082P05LogY ^ 2) 5 0 q11EdgeS002G003082P05LogH6 q11EdgeS002G003082P05LogH5 q11EdgeS002G003082P05LogH6_exact hBridge32
theorem q11EdgeS002G003082P05LogH4_exact : hsum (q11EdgeS002G003082P05LogY ^ 2) 4 2 = q11EdgeS002G003082P05LogH4 := by
  have hBridge1 : q11EdgeS002G003082P05LogY = N3.frac (183956191913) (2382979447465) := rfl
  have hInt2 : (2382979447465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2382979447465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5678591047040596694926225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (183956191913 : Int) * (183956191913 : Int) * (5678591047040596694926225 : Int) = (33839880543132486599569 : Int) * 2382979447465 * 2382979447465 := rfl
  have hBridge6 : (q11EdgeS002G003082P05LogY * q11EdgeS002G003082P05LogY) = N3.frac (33839880543132486599569) (5678591047040596694926225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G003082P05LogY ^ 2) = (q11EdgeS002G003082P05LogY * q11EdgeS002G003082P05LogY) := pow_two q11EdgeS002G003082P05LogY
  have hBridge8 : (q11EdgeS002G003082P05LogY ^ 2) = N3.frac (33839880543132486599569) (5678591047040596694926225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G003082P05LogH4 = N3.frac (62769060442334756023584596) (562180513657019072797696275) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G003082P05LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5678591047040596694926225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (62464501517446563644188475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (33839880543132486599569 : Int) * (1 : Int) * (62464501517446563644188475 : Int) = (33839880543132486599569 : Int) * 5678591047040596694926225 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G003082P05LogY ^ 2) * q11EdgeS002G003082P05LogH5) = N3.frac (33839880543132486599569) (62464501517446563644188475) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (62464501517446563644188475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (562180513657019072797696275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 62464501517446563644188475 + (33839880543132486599569 : Int) * 9) * (562180513657019072797696275 : Int) = (62769060442334756023584596 : Int) * 9 * 62464501517446563644188475 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G003082P05LogY ^ 2) * q11EdgeS002G003082P05LogH5)) = N3.frac (62769060442334756023584596) (562180513657019072797696275) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (562180513657019072797696275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (562180513657019072797696275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (62769060442334756023584596 : Int) * 562180513657019072797696275 = (62769060442334756023584596 : Int) * 562180513657019072797696275 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G003082P05LogY ^ 2) * q11EdgeS002G003082P05LogH5)) = q11EdgeS002G003082P05LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G003082P05LogY ^ 2) 4 1 q11EdgeS002G003082P05LogH5 q11EdgeS002G003082P05LogH4 q11EdgeS002G003082P05LogH5_exact hBridge32
theorem q11EdgeS002G003082P05LogH3_exact : hsum (q11EdgeS002G003082P05LogY ^ 2) 3 3 = q11EdgeS002G003082P05LogH3 := by
  have hBridge1 : q11EdgeS002G003082P05LogY = N3.frac (183956191913) (2382979447465) := rfl
  have hInt2 : (2382979447465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2382979447465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5678591047040596694926225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (183956191913 : Int) * (183956191913 : Int) * (5678591047040596694926225 : Int) = (33839880543132486599569 : Int) * 2382979447465 * 2382979447465 := rfl
  have hBridge6 : (q11EdgeS002G003082P05LogY * q11EdgeS002G003082P05LogY) = N3.frac (33839880543132486599569) (5678591047040596694926225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G003082P05LogY ^ 2) = (q11EdgeS002G003082P05LogY * q11EdgeS002G003082P05LogY) := pow_two q11EdgeS002G003082P05LogY
  have hBridge8 : (q11EdgeS002G003082P05LogY ^ 2) = N3.frac (33839880543132486599569) (5678591047040596694926225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G003082P05LogH3 = N3.frac (3207261914223645302906260868627675860420792822785743) (22346752621714026844125492459669279506982127576183125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G003082P05LogH4 = N3.frac (62769060442334756023584596) (562180513657019072797696275) := rfl
  have hInt19 : (5678591047040596694926225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (562180513657019072797696275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3192393231673432406303641779952754215283161082311875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (33839880543132486599569 : Int) * (62769060442334756023584596 : Int) * (3192393231673432406303641779952754215283161082311875 : Int) = (2124097507173270943231298382131663591090248639124 : Int) * 5678591047040596694926225 * 562180513657019072797696275 := rfl
  have hBridge23 : ((q11EdgeS002G003082P05LogY ^ 2) * q11EdgeS002G003082P05LogH4) = N3.frac (2124097507173270943231298382131663591090248639124) (3192393231673432406303641779952754215283161082311875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3192393231673432406303641779952754215283161082311875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (22346752621714026844125492459669279506982127576183125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3192393231673432406303641779952754215283161082311875 + (2124097507173270943231298382131663591090248639124 : Int) * 7) * (22346752621714026844125492459669279506982127576183125 : Int) = (3207261914223645302906260868627675860420792822785743 : Int) * 7 * 3192393231673432406303641779952754215283161082311875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G003082P05LogY ^ 2) * q11EdgeS002G003082P05LogH4)) = N3.frac (3207261914223645302906260868627675860420792822785743) (22346752621714026844125492459669279506982127576183125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (22346752621714026844125492459669279506982127576183125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (22346752621714026844125492459669279506982127576183125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3207261914223645302906260868627675860420792822785743 : Int) * 22346752621714026844125492459669279506982127576183125 = (3207261914223645302906260868627675860420792822785743 : Int) * 22346752621714026844125492459669279506982127576183125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G003082P05LogY ^ 2) * q11EdgeS002G003082P05LogH4)) = q11EdgeS002G003082P05LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G003082P05LogY ^ 2) 3 2 q11EdgeS002G003082P05LogH4 q11EdgeS002G003082P05LogH3 q11EdgeS002G003082P05LogH4_exact hBridge32
theorem q11EdgeS002G003082P05LogH2_exact : hsum (q11EdgeS002G003082P05LogY ^ 2) 2 4 = q11EdgeS002G003082P05LogH2 := by
  have hBridge1 : q11EdgeS002G003082P05LogY = N3.frac (183956191913) (2382979447465) := rfl
  have hInt2 : (2382979447465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2382979447465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5678591047040596694926225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (183956191913 : Int) * (183956191913 : Int) * (5678591047040596694926225 : Int) = (33839880543132486599569 : Int) * 2382979447465 * 2382979447465 := rfl
  have hBridge6 : (q11EdgeS002G003082P05LogY * q11EdgeS002G003082P05LogY) = N3.frac (33839880543132486599569) (5678591047040596694926225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G003082P05LogY ^ 2) = (q11EdgeS002G003082P05LogY * q11EdgeS002G003082P05LogY) := pow_two q11EdgeS002G003082P05LogY
  have hBridge8 : (q11EdgeS002G003082P05LogY ^ 2) = N3.frac (33839880543132486599569) (5678591047040596694926225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G003082P05LogH2 = N3.frac (25488147233667117574890139386299874000550793095428273361821185198479716135392) (126898069368096254930144229076289802017973918977927906765515664127838964953125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G003082P05LogH3 = N3.frac (3207261914223645302906260868627675860420792822785743) (22346752621714026844125492459669279506982127576183125) := rfl
  have hInt19 : (5678591047040596694926225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (22346752621714026844125492459669279506982127576183125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (126898069368096254930144229076289802017973918977927906765515664127838964953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (33839880543132486599569 : Int) * (3207261914223645302906260868627675860420792822785743 : Int) * (126898069368096254930144229076289802017973918977927906765515664127838964953125 : Int) = (108533360047866588861293571041913596956009299842692008718052372911923144767 : Int) * 5678591047040596694926225 * 22346752621714026844125492459669279506982127576183125 := rfl
  have hBridge23 : ((q11EdgeS002G003082P05LogY ^ 2) * q11EdgeS002G003082P05LogH3) = N3.frac (108533360047866588861293571041913596956009299842692008718052372911923144767) (126898069368096254930144229076289802017973918977927906765515664127838964953125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (126898069368096254930144229076289802017973918977927906765515664127838964953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (126898069368096254930144229076289802017973918977927906765515664127838964953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 126898069368096254930144229076289802017973918977927906765515664127838964953125 + (108533360047866588861293571041913596956009299842692008718052372911923144767 : Int) * 5) * (126898069368096254930144229076289802017973918977927906765515664127838964953125 : Int) = (25488147233667117574890139386299874000550793095428273361821185198479716135392 : Int) * 5 * 126898069368096254930144229076289802017973918977927906765515664127838964953125 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G003082P05LogY ^ 2) * q11EdgeS002G003082P05LogH3)) = N3.frac (25488147233667117574890139386299874000550793095428273361821185198479716135392) (126898069368096254930144229076289802017973918977927906765515664127838964953125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (126898069368096254930144229076289802017973918977927906765515664127838964953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (126898069368096254930144229076289802017973918977927906765515664127838964953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (25488147233667117574890139386299874000550793095428273361821185198479716135392 : Int) * 126898069368096254930144229076289802017973918977927906765515664127838964953125 = (25488147233667117574890139386299874000550793095428273361821185198479716135392 : Int) * 126898069368096254930144229076289802017973918977927906765515664127838964953125 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G003082P05LogY ^ 2) * q11EdgeS002G003082P05LogH3)) = q11EdgeS002G003082P05LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G003082P05LogY ^ 2) 2 3 q11EdgeS002G003082P05LogH3 q11EdgeS002G003082P05LogH2 q11EdgeS002G003082P05LogH3_exact hBridge32
theorem q11EdgeS002G003082P05LogH1_exact : hsum (q11EdgeS002G003082P05LogY ^ 2) 1 5 = q11EdgeS002G003082P05LogH1 := by
  have hBridge1 : q11EdgeS002G003082P05LogY = N3.frac (183956191913) (2382979447465) := rfl
  have hInt2 : (2382979447465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2382979447465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5678591047040596694926225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (183956191913 : Int) * (183956191913 : Int) * (5678591047040596694926225 : Int) = (33839880543132486599569 : Int) * 2382979447465 * 2382979447465 := rfl
  have hBridge6 : (q11EdgeS002G003082P05LogY * q11EdgeS002G003082P05LogY) = N3.frac (33839880543132486599569) (5678591047040596694926225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G003082P05LogY ^ 2) = (q11EdgeS002G003082P05LogY * q11EdgeS002G003082P05LogY) := pow_two q11EdgeS002G003082P05LogY
  have hBridge8 : (q11EdgeS002G003082P05LogY ^ 2) = N3.frac (33839880543132486599569) (5678591047040596694926225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G003082P05LogH1 = N3.frac (241063262724455728967654444402244714006893332231896332607976925214686300163131787206470849562245580423) (720602240600407982889410170975746360083018107711595593532933603744956854453256801020161385282458203125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G003082P05LogH2 = N3.frac (25488147233667117574890139386299874000550793095428273361821185198479716135392) (126898069368096254930144229076289802017973918977927906765515664127838964953125) := rfl
  have hInt19 : (5678591047040596694926225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (126898069368096254930144229076289802017973918977927906765515664127838964953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (720602240600407982889410170975746360083018107711595593532933603744956854453256801020161385282458203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (33839880543132486599569 : Int) * (25488147233667117574890139386299874000550793095428273361821185198479716135392 : Int) * (720602240600407982889410170975746360083018107711595593532933603744956854453256801020161385282458203125 : Int) = (862515857653068004517720743662593979220629661364468096999057299700682012046186866417054468092846048 : Int) * 5678591047040596694926225 * 126898069368096254930144229076289802017973918977927906765515664127838964953125 := rfl
  have hBridge23 : ((q11EdgeS002G003082P05LogY ^ 2) * q11EdgeS002G003082P05LogH2) = N3.frac (862515857653068004517720743662593979220629661364468096999057299700682012046186866417054468092846048) (720602240600407982889410170975746360083018107711595593532933603744956854453256801020161385282458203125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (720602240600407982889410170975746360083018107711595593532933603744956854453256801020161385282458203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (720602240600407982889410170975746360083018107711595593532933603744956854453256801020161385282458203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 720602240600407982889410170975746360083018107711595593532933603744956854453256801020161385282458203125 + (862515857653068004517720743662593979220629661364468096999057299700682012046186866417054468092846048 : Int) * 3) * (720602240600407982889410170975746360083018107711595593532933603744956854453256801020161385282458203125 : Int) = (241063262724455728967654444402244714006893332231896332607976925214686300163131787206470849562245580423 : Int) * 3 * 720602240600407982889410170975746360083018107711595593532933603744956854453256801020161385282458203125 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G003082P05LogY ^ 2) * q11EdgeS002G003082P05LogH2)) = N3.frac (241063262724455728967654444402244714006893332231896332607976925214686300163131787206470849562245580423) (720602240600407982889410170975746360083018107711595593532933603744956854453256801020161385282458203125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (720602240600407982889410170975746360083018107711595593532933603744956854453256801020161385282458203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (720602240600407982889410170975746360083018107711595593532933603744956854453256801020161385282458203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (241063262724455728967654444402244714006893332231896332607976925214686300163131787206470849562245580423 : Int) * 720602240600407982889410170975746360083018107711595593532933603744956854453256801020161385282458203125 = (241063262724455728967654444402244714006893332231896332607976925214686300163131787206470849562245580423 : Int) * 720602240600407982889410170975746360083018107711595593532933603744956854453256801020161385282458203125 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G003082P05LogY ^ 2) * q11EdgeS002G003082P05LogH2)) = q11EdgeS002G003082P05LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G003082P05LogY ^ 2) 1 4 q11EdgeS002G003082P05LogH2 q11EdgeS002G003082P05LogH1 q11EdgeS002G003082P05LogH2_exact hBridge32
theorem q11EdgeS002G003082P05LogH0_exact : hsum (q11EdgeS002G003082P05LogY ^ 2) 0 6 = q11EdgeS002G003082P05LogH0 := by
  have hBridge1 : q11EdgeS002G003082P05LogY = N3.frac (183956191913) (2382979447465) := rfl
  have hInt2 : (2382979447465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2382979447465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5678591047040596694926225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (183956191913 : Int) * (183956191913 : Int) * (5678591047040596694926225 : Int) = (33839880543132486599569 : Int) * 2382979447465 * 2382979447465 := rfl
  have hBridge6 : (q11EdgeS002G003082P05LogY * q11EdgeS002G003082P05LogY) = N3.frac (33839880543132486599569) (5678591047040596694926225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G003082P05LogY ^ 2) = (q11EdgeS002G003082P05LogY * q11EdgeS002G003082P05LogY) := pow_two q11EdgeS002G003082P05LogY
  have hBridge8 : (q11EdgeS002G003082P05LogY ^ 2) = N3.frac (33839880543132486599569) (5678591047040596694926225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G003082P05LogH0 = N3.frac (4100162983964804089752859520189866240804773947814123130276114833377768359856223975952103707336753591836075104077143259926090812) (4092005431950870745507942737470244039013598795203863168603887995249135178153138844857062975130486878531159460198300317939453125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G003082P05LogH1 = N3.frac (241063262724455728967654444402244714006893332231896332607976925214686300163131787206470849562245580423) (720602240600407982889410170975746360083018107711595593532933603744956854453256801020161385282458203125) := rfl
  have hInt19 : (5678591047040596694926225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (720602240600407982889410170975746360083018107711595593532933603744956854453256801020161385282458203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4092005431950870745507942737470244039013598795203863168603887995249135178153138844857062975130486878531159460198300317939453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (33839880543132486599569 : Int) * (241063262724455728967654444402244714006893332231896332607976925214686300163131787206470849562245580423 : Int) * (4092005431950870745507942737470244039013598795203863168603887995249135178153138844857062975130486878531159460198300317939453125 : Int) = (8157552013933344244916782719622201791175152610259961672226838128633181703085131095040732206266713304915643878842941986637687 : Int) * 5678591047040596694926225 * 720602240600407982889410170975746360083018107711595593532933603744956854453256801020161385282458203125 := rfl
  have hBridge23 : ((q11EdgeS002G003082P05LogY ^ 2) * q11EdgeS002G003082P05LogH1) = N3.frac (8157552013933344244916782719622201791175152610259961672226838128633181703085131095040732206266713304915643878842941986637687) (4092005431950870745507942737470244039013598795203863168603887995249135178153138844857062975130486878531159460198300317939453125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4092005431950870745507942737470244039013598795203863168603887995249135178153138844857062975130486878531159460198300317939453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4092005431950870745507942737470244039013598795203863168603887995249135178153138844857062975130486878531159460198300317939453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4092005431950870745507942737470244039013598795203863168603887995249135178153138844857062975130486878531159460198300317939453125 + (8157552013933344244916782719622201791175152610259961672226838128633181703085131095040732206266713304915643878842941986637687 : Int) * 1) * (4092005431950870745507942737470244039013598795203863168603887995249135178153138844857062975130486878531159460198300317939453125 : Int) = (4100162983964804089752859520189866240804773947814123130276114833377768359856223975952103707336753591836075104077143259926090812 : Int) * 1 * 4092005431950870745507942737470244039013598795203863168603887995249135178153138844857062975130486878531159460198300317939453125 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G003082P05LogY ^ 2) * q11EdgeS002G003082P05LogH1)) = N3.frac (4100162983964804089752859520189866240804773947814123130276114833377768359856223975952103707336753591836075104077143259926090812) (4092005431950870745507942737470244039013598795203863168603887995249135178153138844857062975130486878531159460198300317939453125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4092005431950870745507942737470244039013598795203863168603887995249135178153138844857062975130486878531159460198300317939453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4092005431950870745507942737470244039013598795203863168603887995249135178153138844857062975130486878531159460198300317939453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4100162983964804089752859520189866240804773947814123130276114833377768359856223975952103707336753591836075104077143259926090812 : Int) * 4092005431950870745507942737470244039013598795203863168603887995249135178153138844857062975130486878531159460198300317939453125 = (4100162983964804089752859520189866240804773947814123130276114833377768359856223975952103707336753591836075104077143259926090812 : Int) * 4092005431950870745507942737470244039013598795203863168603887995249135178153138844857062975130486878531159460198300317939453125 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G003082P05LogY ^ 2) * q11EdgeS002G003082P05LogH1)) = q11EdgeS002G003082P05LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G003082P05LogY ^ 2) 0 5 q11EdgeS002G003082P05LogH1 q11EdgeS002G003082P05LogH0 q11EdgeS002G003082P05LogH1_exact hBridge32
theorem q11EdgeS002G003082P05LogP0_exact : (q11EdgeS002G003082P05LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G003082P05LogP0 := by
  have hBridge1 : q11EdgeS002G003082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G003082P05LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G003082P05LogP1_exact : (q11EdgeS002G003082P05LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G003082P05LogP1 := by
  have hBridge1 : q11EdgeS002G003082P05LogP1 = N3.frac (33839880543132486599569) (5678591047040596694926225) := rfl
  have hBridge2 : q11EdgeS002G003082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G003082P05LogY = N3.frac (183956191913) (2382979447465) := rfl
  have hInt4 : (2382979447465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2382979447465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5678591047040596694926225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (183956191913 : Int) * (183956191913 : Int) * (5678591047040596694926225 : Int) = (33839880543132486599569 : Int) * 2382979447465 * 2382979447465 := rfl
  have hBridge8 : (q11EdgeS002G003082P05LogY * q11EdgeS002G003082P05LogY) = N3.frac (33839880543132486599569) (5678591047040596694926225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G003082P05LogY ^ 2) = (q11EdgeS002G003082P05LogY * q11EdgeS002G003082P05LogY) := pow_two q11EdgeS002G003082P05LogY
  have hBridge10 : (q11EdgeS002G003082P05LogY ^ 2) = N3.frac (33839880543132486599569) (5678591047040596694926225) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5678591047040596694926225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5678591047040596694926225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (33839880543132486599569 : Int) * (5678591047040596694926225 : Int) = (33839880543132486599569 : Int) * 1 * 5678591047040596694926225 := rfl
  have hBridge15 : (q11EdgeS002G003082P05LogP0 * (q11EdgeS002G003082P05LogY ^ 2)) = N3.frac (33839880543132486599569) (5678591047040596694926225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5678591047040596694926225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5678591047040596694926225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (33839880543132486599569 : Int) * 5678591047040596694926225 = (33839880543132486599569 : Int) * 5678591047040596694926225 := rfl
  have hBridge19 : (q11EdgeS002G003082P05LogP0 * (q11EdgeS002G003082P05LogY ^ 2)) = q11EdgeS002G003082P05LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G003082P05LogY ^ 2) 0 q11EdgeS002G003082P05LogP0 q11EdgeS002G003082P05LogP1 q11EdgeS002G003082P05LogP0_exact hBridge19
theorem q11EdgeS002G003082P05LogP2_exact : (q11EdgeS002G003082P05LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G003082P05LogP2 := by
  have hBridge1 : q11EdgeS002G003082P05LogP2 = N3.frac (1145137515173476636254944023270999356550985761) (32246396279529620265693351312654082982658192750625) := rfl
  have hBridge2 : q11EdgeS002G003082P05LogP1 = N3.frac (33839880543132486599569) (5678591047040596694926225) := rfl
  have hBridge3 : q11EdgeS002G003082P05LogY = N3.frac (183956191913) (2382979447465) := rfl
  have hInt4 : (2382979447465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2382979447465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5678591047040596694926225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (183956191913 : Int) * (183956191913 : Int) * (5678591047040596694926225 : Int) = (33839880543132486599569 : Int) * 2382979447465 * 2382979447465 := rfl
  have hBridge8 : (q11EdgeS002G003082P05LogY * q11EdgeS002G003082P05LogY) = N3.frac (33839880543132486599569) (5678591047040596694926225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G003082P05LogY ^ 2) = (q11EdgeS002G003082P05LogY * q11EdgeS002G003082P05LogY) := pow_two q11EdgeS002G003082P05LogY
  have hBridge10 : (q11EdgeS002G003082P05LogY ^ 2) = N3.frac (33839880543132486599569) (5678591047040596694926225) := hBridge9.trans hBridge8
  have hInt11 : (5678591047040596694926225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5678591047040596694926225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32246396279529620265693351312654082982658192750625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (33839880543132486599569 : Int) * (33839880543132486599569 : Int) * (32246396279529620265693351312654082982658192750625 : Int) = (1145137515173476636254944023270999356550985761 : Int) * 5678591047040596694926225 * 5678591047040596694926225 := rfl
  have hBridge15 : (q11EdgeS002G003082P05LogP1 * (q11EdgeS002G003082P05LogY ^ 2)) = N3.frac (1145137515173476636254944023270999356550985761) (32246396279529620265693351312654082982658192750625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (32246396279529620265693351312654082982658192750625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (32246396279529620265693351312654082982658192750625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1145137515173476636254944023270999356550985761 : Int) * 32246396279529620265693351312654082982658192750625 = (1145137515173476636254944023270999356550985761 : Int) * 32246396279529620265693351312654082982658192750625 := rfl
  have hBridge19 : (q11EdgeS002G003082P05LogP1 * (q11EdgeS002G003082P05LogY ^ 2)) = q11EdgeS002G003082P05LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G003082P05LogY ^ 2) 1 q11EdgeS002G003082P05LogP1 q11EdgeS002G003082P05LogP2 q11EdgeS002G003082P05LogP1_exact hBridge19
theorem q11EdgeS002G003082P05LogP3_exact : (q11EdgeS002G003082P05LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G003082P05LogP3 := by
  have hBridge1 : q11EdgeS002G003082P05LogP3 = N3.frac (38751316718930014668292996701319516178522837350455775330449827737009) (183114097212260108124306246863333047644984010069160038622677726014197640625) := rfl
  have hBridge2 : q11EdgeS002G003082P05LogP2 = N3.frac (1145137515173476636254944023270999356550985761) (32246396279529620265693351312654082982658192750625) := rfl
  have hBridge3 : q11EdgeS002G003082P05LogY = N3.frac (183956191913) (2382979447465) := rfl
  have hInt4 : (2382979447465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2382979447465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5678591047040596694926225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (183956191913 : Int) * (183956191913 : Int) * (5678591047040596694926225 : Int) = (33839880543132486599569 : Int) * 2382979447465 * 2382979447465 := rfl
  have hBridge8 : (q11EdgeS002G003082P05LogY * q11EdgeS002G003082P05LogY) = N3.frac (33839880543132486599569) (5678591047040596694926225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G003082P05LogY ^ 2) = (q11EdgeS002G003082P05LogY * q11EdgeS002G003082P05LogY) := pow_two q11EdgeS002G003082P05LogY
  have hBridge10 : (q11EdgeS002G003082P05LogY ^ 2) = N3.frac (33839880543132486599569) (5678591047040596694926225) := hBridge9.trans hBridge8
  have hInt11 : (32246396279529620265693351312654082982658192750625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5678591047040596694926225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (183114097212260108124306246863333047644984010069160038622677726014197640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1145137515173476636254944023270999356550985761 : Int) * (33839880543132486599569 : Int) * (183114097212260108124306246863333047644984010069160038622677726014197640625 : Int) = (38751316718930014668292996701319516178522837350455775330449827737009 : Int) * 32246396279529620265693351312654082982658192750625 * 5678591047040596694926225 := rfl
  have hBridge15 : (q11EdgeS002G003082P05LogP2 * (q11EdgeS002G003082P05LogY ^ 2)) = N3.frac (38751316718930014668292996701319516178522837350455775330449827737009) (183114097212260108124306246863333047644984010069160038622677726014197640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (183114097212260108124306246863333047644984010069160038622677726014197640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (183114097212260108124306246863333047644984010069160038622677726014197640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (38751316718930014668292996701319516178522837350455775330449827737009 : Int) * 183114097212260108124306246863333047644984010069160038622677726014197640625 = (38751316718930014668292996701319516178522837350455775330449827737009 : Int) * 183114097212260108124306246863333047644984010069160038622677726014197640625 := rfl
  have hBridge19 : (q11EdgeS002G003082P05LogP2 * (q11EdgeS002G003082P05LogY ^ 2)) = q11EdgeS002G003082P05LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G003082P05LogY ^ 2) 2 q11EdgeS002G003082P05LogP2 q11EdgeS002G003082P05LogP3 q11EdgeS002G003082P05LogP2_exact hBridge19
theorem q11EdgeS002G003082P05LogP4_exact : (q11EdgeS002G003082P05LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G003082P05LogP4 := by
  have hBridge1 : q11EdgeS002G003082P05LogP4 = N3.frac (1311339928657684433333185153871638908570503434770710836056840072301161315095925140824749121) (1039830073016461735771154647872649870249665379093211534679557869761842502818552382424475303437890625) := rfl
  have hBridge2 : q11EdgeS002G003082P05LogP3 = N3.frac (38751316718930014668292996701319516178522837350455775330449827737009) (183114097212260108124306246863333047644984010069160038622677726014197640625) := rfl
  have hBridge3 : q11EdgeS002G003082P05LogY = N3.frac (183956191913) (2382979447465) := rfl
  have hInt4 : (2382979447465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2382979447465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5678591047040596694926225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (183956191913 : Int) * (183956191913 : Int) * (5678591047040596694926225 : Int) = (33839880543132486599569 : Int) * 2382979447465 * 2382979447465 := rfl
  have hBridge8 : (q11EdgeS002G003082P05LogY * q11EdgeS002G003082P05LogY) = N3.frac (33839880543132486599569) (5678591047040596694926225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G003082P05LogY ^ 2) = (q11EdgeS002G003082P05LogY * q11EdgeS002G003082P05LogY) := pow_two q11EdgeS002G003082P05LogY
  have hBridge10 : (q11EdgeS002G003082P05LogY ^ 2) = N3.frac (33839880543132486599569) (5678591047040596694926225) := hBridge9.trans hBridge8
  have hInt11 : (183114097212260108124306246863333047644984010069160038622677726014197640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5678591047040596694926225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1039830073016461735771154647872649870249665379093211534679557869761842502818552382424475303437890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (38751316718930014668292996701319516178522837350455775330449827737009 : Int) * (33839880543132486599569 : Int) * (1039830073016461735771154647872649870249665379093211534679557869761842502818552382424475303437890625 : Int) = (1311339928657684433333185153871638908570503434770710836056840072301161315095925140824749121 : Int) * 183114097212260108124306246863333047644984010069160038622677726014197640625 * 5678591047040596694926225 := rfl
  have hBridge15 : (q11EdgeS002G003082P05LogP3 * (q11EdgeS002G003082P05LogY ^ 2)) = N3.frac (1311339928657684433333185153871638908570503434770710836056840072301161315095925140824749121) (1039830073016461735771154647872649870249665379093211534679557869761842502818552382424475303437890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1039830073016461735771154647872649870249665379093211534679557869761842502818552382424475303437890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1039830073016461735771154647872649870249665379093211534679557869761842502818552382424475303437890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1311339928657684433333185153871638908570503434770710836056840072301161315095925140824749121 : Int) * 1039830073016461735771154647872649870249665379093211534679557869761842502818552382424475303437890625 = (1311339928657684433333185153871638908570503434770710836056840072301161315095925140824749121 : Int) * 1039830073016461735771154647872649870249665379093211534679557869761842502818552382424475303437890625 := rfl
  have hBridge19 : (q11EdgeS002G003082P05LogP3 * (q11EdgeS002G003082P05LogY ^ 2)) = q11EdgeS002G003082P05LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G003082P05LogY ^ 2) 3 q11EdgeS002G003082P05LogP3 q11EdgeS002G003082P05LogP4 q11EdgeS002G003082P05LogP3_exact hBridge19
theorem q11EdgeS002G003082P05LogP5_exact : (q11EdgeS002G003082P05LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G003082P05LogP5 := by
  have hBridge1 : q11EdgeS002G003082P05LogP5 = N3.frac (44375586537215918531012544589911112999097062600117587778126331482592933800601326319106750021540301174198811728849) (5904769743074849560617521987691549839846462907942082494377904755049257111332090685219427092540385106105569206635353994140625) := rfl
  have hBridge2 : q11EdgeS002G003082P05LogP4 = N3.frac (1311339928657684433333185153871638908570503434770710836056840072301161315095925140824749121) (1039830073016461735771154647872649870249665379093211534679557869761842502818552382424475303437890625) := rfl
  have hBridge3 : q11EdgeS002G003082P05LogY = N3.frac (183956191913) (2382979447465) := rfl
  have hInt4 : (2382979447465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2382979447465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5678591047040596694926225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (183956191913 : Int) * (183956191913 : Int) * (5678591047040596694926225 : Int) = (33839880543132486599569 : Int) * 2382979447465 * 2382979447465 := rfl
  have hBridge8 : (q11EdgeS002G003082P05LogY * q11EdgeS002G003082P05LogY) = N3.frac (33839880543132486599569) (5678591047040596694926225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G003082P05LogY ^ 2) = (q11EdgeS002G003082P05LogY * q11EdgeS002G003082P05LogY) := pow_two q11EdgeS002G003082P05LogY
  have hBridge10 : (q11EdgeS002G003082P05LogY ^ 2) = N3.frac (33839880543132486599569) (5678591047040596694926225) := hBridge9.trans hBridge8
  have hInt11 : (1039830073016461735771154647872649870249665379093211534679557869761842502818552382424475303437890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5678591047040596694926225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5904769743074849560617521987691549839846462907942082494377904755049257111332090685219427092540385106105569206635353994140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1311339928657684433333185153871638908570503434770710836056840072301161315095925140824749121 : Int) * (33839880543132486599569 : Int) * (5904769743074849560617521987691549839846462907942082494377904755049257111332090685219427092540385106105569206635353994140625 : Int) = (44375586537215918531012544589911112999097062600117587778126331482592933800601326319106750021540301174198811728849 : Int) * 1039830073016461735771154647872649870249665379093211534679557869761842502818552382424475303437890625 * 5678591047040596694926225 := rfl
  have hBridge15 : (q11EdgeS002G003082P05LogP4 * (q11EdgeS002G003082P05LogY ^ 2)) = N3.frac (44375586537215918531012544589911112999097062600117587778126331482592933800601326319106750021540301174198811728849) (5904769743074849560617521987691549839846462907942082494377904755049257111332090685219427092540385106105569206635353994140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5904769743074849560617521987691549839846462907942082494377904755049257111332090685219427092540385106105569206635353994140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5904769743074849560617521987691549839846462907942082494377904755049257111332090685219427092540385106105569206635353994140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (44375586537215918531012544589911112999097062600117587778126331482592933800601326319106750021540301174198811728849 : Int) * 5904769743074849560617521987691549839846462907942082494377904755049257111332090685219427092540385106105569206635353994140625 = (44375586537215918531012544589911112999097062600117587778126331482592933800601326319106750021540301174198811728849 : Int) * 5904769743074849560617521987691549839846462907942082494377904755049257111332090685219427092540385106105569206635353994140625 := rfl
  have hBridge19 : (q11EdgeS002G003082P05LogP4 * (q11EdgeS002G003082P05LogY ^ 2)) = q11EdgeS002G003082P05LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G003082P05LogY ^ 2) 4 q11EdgeS002G003082P05LogP4 q11EdgeS002G003082P05LogP5 q11EdgeS002G003082P05LogP4_exact hBridge19
theorem q11EdgeS002G003082P05LogP6_exact : (q11EdgeS002G003082P05LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G003082P05LogP6 := by
  have hBridge1 : q11EdgeS002G003082P05LogP6 = N3.frac (1501664547450824877451680182471563772580818376195386631356377750558039795404485112320203512405336265298999214643059205368922638068266081) (33530772597861045101663757792618805643561958041941096459177662776297111354468546886500704904040740448911765889221357704482872658082010499316650390625) := rfl
  have hBridge2 : q11EdgeS002G003082P05LogP5 = N3.frac (44375586537215918531012544589911112999097062600117587778126331482592933800601326319106750021540301174198811728849) (5904769743074849560617521987691549839846462907942082494377904755049257111332090685219427092540385106105569206635353994140625) := rfl
  have hBridge3 : q11EdgeS002G003082P05LogY = N3.frac (183956191913) (2382979447465) := rfl
  have hInt4 : (2382979447465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2382979447465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5678591047040596694926225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (183956191913 : Int) * (183956191913 : Int) * (5678591047040596694926225 : Int) = (33839880543132486599569 : Int) * 2382979447465 * 2382979447465 := rfl
  have hBridge8 : (q11EdgeS002G003082P05LogY * q11EdgeS002G003082P05LogY) = N3.frac (33839880543132486599569) (5678591047040596694926225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G003082P05LogY ^ 2) = (q11EdgeS002G003082P05LogY * q11EdgeS002G003082P05LogY) := pow_two q11EdgeS002G003082P05LogY
  have hBridge10 : (q11EdgeS002G003082P05LogY ^ 2) = N3.frac (33839880543132486599569) (5678591047040596694926225) := hBridge9.trans hBridge8
  have hInt11 : (5904769743074849560617521987691549839846462907942082494377904755049257111332090685219427092540385106105569206635353994140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5678591047040596694926225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (33530772597861045101663757792618805643561958041941096459177662776297111354468546886500704904040740448911765889221357704482872658082010499316650390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (44375586537215918531012544589911112999097062600117587778126331482592933800601326319106750021540301174198811728849 : Int) * (33839880543132486599569 : Int) * (33530772597861045101663757792618805643561958041941096459177662776297111354468546886500704904040740448911765889221357704482872658082010499316650390625 : Int) = (1501664547450824877451680182471563772580818376195386631356377750558039795404485112320203512405336265298999214643059205368922638068266081 : Int) * 5904769743074849560617521987691549839846462907942082494377904755049257111332090685219427092540385106105569206635353994140625 * 5678591047040596694926225 := rfl
  have hBridge15 : (q11EdgeS002G003082P05LogP5 * (q11EdgeS002G003082P05LogY ^ 2)) = N3.frac (1501664547450824877451680182471563772580818376195386631356377750558039795404485112320203512405336265298999214643059205368922638068266081) (33530772597861045101663757792618805643561958041941096459177662776297111354468546886500704904040740448911765889221357704482872658082010499316650390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (33530772597861045101663757792618805643561958041941096459177662776297111354468546886500704904040740448911765889221357704482872658082010499316650390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (33530772597861045101663757792618805643561958041941096459177662776297111354468546886500704904040740448911765889221357704482872658082010499316650390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1501664547450824877451680182471563772580818376195386631356377750558039795404485112320203512405336265298999214643059205368922638068266081 : Int) * 33530772597861045101663757792618805643561958041941096459177662776297111354468546886500704904040740448911765889221357704482872658082010499316650390625 = (1501664547450824877451680182471563772580818376195386631356377750558039795404485112320203512405336265298999214643059205368922638068266081 : Int) * 33530772597861045101663757792618805643561958041941096459177662776297111354468546886500704904040740448911765889221357704482872658082010499316650390625 := rfl
  have hBridge19 : (q11EdgeS002G003082P05LogP5 * (q11EdgeS002G003082P05LogY ^ 2)) = q11EdgeS002G003082P05LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G003082P05LogY ^ 2) 5 q11EdgeS002G003082P05LogP5 q11EdgeS002G003082P05LogP6 q11EdgeS002G003082P05LogP5_exact hBridge19
def q11EdgeS002G003082P05LogPositive : QI := ⟨((233054332571 : Rat) / 274877906944), ((466108665143 : Rat) / 549755813888)⟩
theorem q11EdgeS002G003082P05LogPositive_exact : logPos q11EdgeS002G003082P05LogArgument q11EdgeS002G003082P05LogK = q11EdgeS002G003082P05LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G003082P05LogArgument q11EdgeS002G003082P05LogK q11EdgeS002G003082P05LogDown q11EdgeS002G003082P05LogUp q11EdgeS002G003082P05LogY q11EdgeS002G003082P05LogH0 q11EdgeS002G003082P05LogP6 q11EdgeS002G003082P05LogPositive
    q11EdgeS002G003082P05LogDown_exact q11EdgeS002G003082P05LogUp_exact q11EdgeS002G003082P05LogY_exact q11EdgeS002G003082P05LogH0_exact q11EdgeS002G003082P05LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G003082P05LogDown = N3.frac (1283467819689) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G003082P05LogUp = N3.frac (641733909845) (549755813888) := rfl
  have hBridge6 : q11EdgeS002G003082P05LogY = N3.frac (183956191913) (2382979447465) := rfl
  have hBridge7 : q11EdgeS002G003082P05LogH0 = N3.frac (4100162983964804089752859520189866240804773947814123130276114833377768359856223975952103707336753591836075104077143259926090812) (4092005431950870745507942737470244039013598795203863168603887995249135178153138844857062975130486878531159460198300317939453125) := rfl
  have hBridge8 : q11EdgeS002G003082P05LogP6 = N3.frac (1501664547450824877451680182471563772580818376195386631356377750558039795404485112320203512405336265298999214643059205368922638068266081) (33530772597861045101663757792618805643561958041941096459177662776297111354468546886500704904040740448911765889221357704482872658082010499316650390625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1283467819689 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1283467819688 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G003082P05LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2382979447465 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2382979447464 rfl
  have hInt15 : (0 : Int) * 2382979447465 ≤ (183956191913 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 183956191913 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS002G003082P05LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2382979447465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4092005431950870745507942737470244039013598795203863168603887995249135178153138844857062975130486878531159460198300317939453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (9751164843254064626156150015305701691967335560616091545553157150369530691854461143672912285379156658078614941249153350975491835136767578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (183956191913 : Int) * (4100162983964804089752859520189866240804773947814123130276114833377768359856223975952103707336753591836075104077143259926090812 : Int) * (9751164843254064626156150015305701691967335560616091545553157150369530691854461143672912285379156658078614941249153350975491835136767578125 : Int) = (754250368752808242772024302636576132391282867910677481404885280968866774433370782807757086482918629858189101882296414279758403608138003356 : Int) * 2382979447465 * 4092005431950870745507942737470244039013598795203863168603887995249135178153138844857062975130486878531159460198300317939453125 := rfl
  have hBridge21 : (q11EdgeS002G003082P05LogY * q11EdgeS002G003082P05LogH0) = N3.frac (754250368752808242772024302636576132391282867910677481404885280968866774433370782807757086482918629858189101882296414279758403608138003356) (9751164843254064626156150015305701691967335560616091545553157150369530691854461143672912285379156658078614941249153350975491835136767578125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (9751164843254064626156150015305701691967335560616091545553157150369530691854461143672912285379156658078614941249153350975491835136767578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (9751164843254064626156150015305701691967335560616091545553157150369530691854461143672912285379156658078614941249153350975491835136767578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (754250368752808242772024302636576132391282867910677481404885280968866774433370782807757086482918629858189101882296414279758403608138003356 : Int) * (9751164843254064626156150015305701691967335560616091545553157150369530691854461143672912285379156658078614941249153350975491835136767578125 : Int) = (1508500737505616485544048605273152264782565735821354962809770561937733548866741565615514172965837259716378203764592828559516807216276006712 : Int) * 1 * 9751164843254064626156150015305701691967335560616091545553157150369530691854461143672912285379156658078614941249153350975491835136767578125 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS002G003082P05LogY * q11EdgeS002G003082P05LogH0)) = N3.frac (1508500737505616485544048605273152264782565735821354962809770561937733548866741565615514172965837259716378203764592828559516807216276006712) (9751164843254064626156150015305701691967335560616091545553157150369530691854461143672912285379156658078614941249153350975491835136767578125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2382979447465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (33530772597861045101663757792618805643561958041941096459177662776297111354468546886500704904040740448911765889221357704482872658082010499316650390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (79903141958325475897210146296870349527863498509278307336367454770930588314147035618314895839564019520797235939234145381705716640312225246317920307926138916015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (183956191913 : Int) * (1501664547450824877451680182471563772580818376195386631356377750558039795404485112320203512405336265298999214643059205368922638068266081 : Int) * (79903141958325475897210146296870349527863498509278307336367454770930588314147035618314895839564019520797235939234145381705716640312225246317920307926138916015625 : Int) = (276240491679812236086655986031037844014095312513995573943028408978178011448518718782926718035252714264641381855714878976266812774536194791584402953 : Int) * 2382979447465 * 33530772597861045101663757792618805643561958041941096459177662776297111354468546886500704904040740448911765889221357704482872658082010499316650390625 := rfl
  have hBridge31 : (q11EdgeS002G003082P05LogY * q11EdgeS002G003082P05LogP6) = N3.frac (276240491679812236086655986031037844014095312513995573943028408978178011448518718782926718035252714264641381855714878976266812774536194791584402953) (79903141958325475897210146296870349527863498509278307336367454770930588314147035618314895839564019520797235939234145381705716640312225246317920307926138916015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2382979447465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2382979447465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5678591047040596694926225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (183956191913 : Int) * (183956191913 : Int) * (5678591047040596694926225 : Int) = (33839880543132486599569 : Int) * 2382979447465 * 2382979447465 := rfl
  have hBridge36 : (q11EdgeS002G003082P05LogY * q11EdgeS002G003082P05LogY) = N3.frac (33839880543132486599569) (5678591047040596694926225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS002G003082P05LogY ^ 2) = (q11EdgeS002G003082P05LogY * q11EdgeS002G003082P05LogY) := pow_two q11EdgeS002G003082P05LogY
  have hBridge38 : (q11EdgeS002G003082P05LogY ^ 2) = N3.frac (33839880543132486599569) (5678591047040596694926225) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5678591047040596694926225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5678591047040596694926225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5678591047040596694926225 - (33839880543132486599569 : Int) * 1) * (5678591047040596694926225 : Int) = (5644751166497464208326656 : Int) * 1 * 5678591047040596694926225 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS002G003082P05LogY ^ 2)) = N3.frac (5644751166497464208326656) (5678591047040596694926225) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (79903141958325475897210146296870349527863498509278307336367454770930588314147035618314895839564019520797235939234145381705716640312225246317920307926138916015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5678591047040596694926225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (79426982862434984172794207506547420574885558945424871960385754512528647831645864124264857326539898525588969684549781609261932782790766329415755785830400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5644751166497464208326656 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (276240491679812236086655986031037844014095312513995573943028408978178011448518718782926718035252714264641381855714878976266812774536194791584402953 : Int) * 5678591047040596694926225 * (79426982862434984172794207506547420574885558945424871960385754512528647831645864124264857326539898525588969684549781609261932782790766329415755785830400000000000 : Int) = (276240491679812236086655986031037844014095312513995573943028408978178011448518718782926718035252714264641381855714878976266812774536194791584402953 : Int) * 79903141958325475897210146296870349527863498509278307336367454770930588314147035618314895839564019520797235939234145381705716640312225246317920307926138916015625 * (5644751166497464208326656 : Int) := rfl
  have hBridge49 : ((q11EdgeS002G003082P05LogY * q11EdgeS002G003082P05LogP6) / ((1 : Rat) - (q11EdgeS002G003082P05LogY ^ 2))) = N3.frac (276240491679812236086655986031037844014095312513995573943028408978178011448518718782926718035252714264641381855714878976266812774536194791584402953) (79426982862434984172794207506547420574885558945424871960385754512528647831645864124264857326539898525588969684549781609261932782790766329415755785830400000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (79426982862434984172794207506547420574885558945424871960385754512528647831645864124264857326539898525588969684549781609261932782790766329415755785830400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (39713491431217492086397103753273710287442779472712435980192877256264323915822932062132428663269949262794484842274890804630966391395383164707877892915200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (276240491679812236086655986031037844014095312513995573943028408978178011448518718782926718035252714264641381855714878976266812774536194791584402953 : Int) * (39713491431217492086397103753273710287442779472712435980192877256264323915822932062132428663269949262794484842274890804630966391395383164707877892915200000000000 : Int) = (276240491679812236086655986031037844014095312513995573943028408978178011448518718782926718035252714264641381855714878976266812774536194791584402953 : Int) * 1 * 79426982862434984172794207506547420574885558945424871960385754512528647831645864124264857326539898525588969684549781609261932782790766329415755785830400000000000 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS002G003082P05LogY * q11EdgeS002G003082P05LogP6) / ((1 : Rat) - (q11EdgeS002G003082P05LogY ^ 2)))) = N3.frac (276240491679812236086655986031037844014095312513995573943028408978178011448518718782926718035252714264641381855714878976266812774536194791584402953) (39713491431217492086397103753273710287442779472712435980192877256264323915822932062132428663269949262794484842274890804630966391395383164707877892915200000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge60 : (q11EdgeS002G003082P05LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS002G003082P05LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge61 : (q11EdgeS002G003082P05LogK : Rat) = N3.frac (1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS002G003082P05LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((641733909845 : Int) * 1099511627776 - (1283467819689 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS002G003082P05LogUp - q11EdgeS002G003082P05LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1283467819689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1283467819689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1283467819689 : Int) = (1 : Int) * 1099511627776 * (1283467819689 : Int) := rfl
  have hBridge76 : ((q11EdgeS002G003082P05LogUp - q11EdgeS002G003082P05LogDown) / q11EdgeS002G003082P05LogDown) = N3.frac (1) (1283467819689) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (9751164843254064626156150015305701691967335560616091545553157150369530691854461143672912285379156658078614941249153350975491835136767578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (39713491431217492086397103753273710287442779472712435980192877256264323915822932062132428663269949262794484842274890804630966391395383164707877892915200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (277994440018522444604779726272915972012099456308987051861350140793850267410760524434927000642889644839561393895924235632416764739767682152955145250406400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((1508500737505616485544048605273152264782565735821354962809770561937733548866741565615514172965837259716378203764592828559516807216276006712 : Int) * 39713491431217492086397103753273710287442779472712435980192877256264323915822932062132428663269949262794484842274890804630966391395383164707877892915200000000000 - (276240491679812236086655986031037844014095312513995573943028408978178011448518718782926718035252714264641381855714878976266812774536194791584402953 : Int) * 9751164843254064626156150015305701691967335560616091545553157150369530691854461143672912285379156658078614941249153350975491835136767578125) * (277994440018522444604779726272915972012099456308987051861350140793850267410760524434927000642889644839561393895924235632416764739767682152955145250406400000000000 : Int) = (43005612614629953758310760134649657258423634906893990101516747408517697605937735627713771056628376449212123615561752975987109118884731018350258937335588299808193 : Int) * 9751164843254064626156150015305701691967335560616091545553157150369530691854461143672912285379156658078614941249153350975491835136767578125 * 39713491431217492086397103753273710287442779472712435980192877256264323915822932062132428663269949262794484842274890804630966391395383164707877892915200000000000 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS002G003082P05LogY * q11EdgeS002G003082P05LogH0)) - ((2 : Rat) * ((q11EdgeS002G003082P05LogY * q11EdgeS002G003082P05LogP6) / ((1 : Rat) - (q11EdgeS002G003082P05LogY ^ 2))))) = N3.frac (43005612614629953758310760134649657258423634906893990101516747408517697605937735627713771056628376449212123615561752975987109118884731018350258937335588299808193) (277994440018522444604779726272915972012099456308987051861350140793850267410760524434927000642889644839561393895924235632416764739767682152955145250406400000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS002G003082P05LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (277994440018522444604779726272915972012099456308987051861350140793850267410760524434927000642889644839561393895924235632416764739767682152955145250406400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (2714789453305883248093552014383945039180658753017451678333497468689944017683208246434833990653219187886341737264885113597819968161793771024952590336000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((43005612614629953758310760134649657258423634906893990101516747408517697605937735627713771056628376449212123615561752975987109118884731018350258937335588299808193 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 277994440018522444604779726272915972012099456308987051861350140793850267410760524434927000642889644839561393895924235632416764739767682152955145250406400000000000) * (2714789453305883248093552014383945039180658753017451678333497468689944017683208246434833990653219187886341737264885113597819968161793771024952590336000000000000000000000 : Int) = (2301725341062593913429660540793709958404158174435135897328501718796174825919348601476474690899510832790490784492815355721420091790634333647605046894321834393761548759737 : Int) * 277994440018522444604779726272915972012099456308987051861350140793850267410760524434927000642889644839561393895924235632416764739767682152955145250406400000000000 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS002G003082P05LogY * q11EdgeS002G003082P05LogH0)) - ((2 : Rat) * ((q11EdgeS002G003082P05LogY * q11EdgeS002G003082P05LogP6) / ((1 : Rat) - (q11EdgeS002G003082P05LogY ^ 2))))) + ((q11EdgeS002G003082P05LogK : Rat) * L2.lo)) = N3.frac (2301725341062593913429660540793709958404158174435135897328501718796174825919348601476474690899510832790490784492815355721420091790634333647605046894321834393761548759737) (2714789453305883248093552014383945039180658753017451678333497468689944017683208246434833990653219187886341737264885113597819968161793771024952590336000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (9751164843254064626156150015305701691967335560616091545553157150369530691854461143672912285379156658078614941249153350975491835136767578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (39713491431217492086397103753273710287442779472712435980192877256264323915822932062132428663269949262794484842274890804630966391395383164707877892915200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (18532962667901496306985315084861064800806630420599136790756676052923351160717368295661800042859309655970759593061615708827784315984512143530343016693760000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((1508500737505616485544048605273152264782565735821354962809770561937733548866741565615514172965837259716378203764592828559516807216276006712 : Int) * 39713491431217492086397103753273710287442779472712435980192877256264323915822932062132428663269949262794484842274890804630966391395383164707877892915200000000000 + (276240491679812236086655986031037844014095312513995573943028408978178011448518718782926718035252714264641381855714878976266812774536194791584402953 : Int) * 9751164843254064626156150015305701691967335560616091545553157150369530691854461143672912285379156658078614941249153350975491835136767578125) * (18532962667901496306985315084861064800806630420599136790756676052923351160717368295661800042859309655970759593061615708827784315984512143530343016693760000000000 : Int) = (2867040840975588075012951833730324696148537962447345829059462889770193333577562007991603354579422494884307810237430530355539275146026583581940162937511365429969 : Int) * 9751164843254064626156150015305701691967335560616091545553157150369530691854461143672912285379156658078614941249153350975491835136767578125 * 39713491431217492086397103753273710287442779472712435980192877256264323915822932062132428663269949262794484842274890804630966391395383164707877892915200000000000 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS002G003082P05LogY * q11EdgeS002G003082P05LogH0)) + ((2 : Rat) * ((q11EdgeS002G003082P05LogY * q11EdgeS002G003082P05LogP6) / ((1 : Rat) - (q11EdgeS002G003082P05LogY ^ 2))))) = N3.frac (2867040840975588075012951833730324696148537962447345829059462889770193333577562007991603354579422494884307810237430530355539275146026583581940162937511365429969) (18532962667901496306985315084861064800806630420599136790756676052923351160717368295661800042859309655970759593061615708827784315984512143530343016693760000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (18532962667901496306985315084861064800806630420599136790756676052923351160717368295661800042859309655970759593061615708827784315984512143530343016693760000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1283467819689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (55598888003704488920955945254583194402419891261797410372270028158770053482152104886985400128577928967912278779184847126483352947953536430591029050081280000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((2867040840975588075012951833730324696148537962447345829059462889770193333577562007991603354579422494884307810237430530355539275146026583581940162937511365429969 : Int) * 1283467819689 + (1 : Int) * 18532962667901496306985315084861064800806630420599136790756676052923351160717368295661800042859309655970759593061615708827784315984512143530343016693760000000000) * (55598888003704488920955945254583194402419891261797410372270028158770053482152104886985400128577928967912278779184847126483352947953536430591029050081280000000000 : Int) = (8601122522970083494249030775897371055755844268681790547647376985806217105673044554443149821460154944815411126803063818034813264661162207574642407000054096289907 : Int) * 18532962667901496306985315084861064800806630420599136790756676052923351160717368295661800042859309655970759593061615708827784315984512143530343016693760000000000 * 1283467819689 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS002G003082P05LogY * q11EdgeS002G003082P05LogH0)) + ((2 : Rat) * ((q11EdgeS002G003082P05LogY * q11EdgeS002G003082P05LogP6) / ((1 : Rat) - (q11EdgeS002G003082P05LogY ^ 2))))) + ((q11EdgeS002G003082P05LogUp - q11EdgeS002G003082P05LogDown) / q11EdgeS002G003082P05LogDown)) = N3.frac (8601122522970083494249030775897371055755844268681790547647376985806217105673044554443149821460154944815411126803063818034813264661162207574642407000054096289907) (55598888003704488920955945254583194402419891261797410372270028158770053482152104886985400128577928967912278779184847126483352947953536430591029050081280000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS002G003082P05LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (55598888003704488920955945254583194402419891261797410372270028158770053482152104886985400128577928967912278779184847126483352947953536430591029050081280000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (2714789453305883248093552014383945039180658753017451678333497468689944017683208246434833990653219187886341737264885113597819968161793771024952590336000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((8601122522970083494249030775897371055755844268681790547647376985806217105673044554443149821460154944815411126803063818034813264661162207574642407000054096289907 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 55598888003704488920955945254583194402419891261797410372270028158770053482152104886985400128577928967912278779184847126483352947953536430591029050081280000000000) * (2714789453305883248093552014383945039180658753017451678333497468689944017683208246434833990653219187886341737264885113597819968161793771024952590336000000000000000000000 : Int) = (2301725341064746879379000269161441603569786750243611274366902470522955831527638028090691764318291680439903470226179181493163437477323828326856705706865290094877731818823 : Int) * 55598888003704488920955945254583194402419891261797410372270028158770053482152104886985400128577928967912278779184847126483352947953536430591029050081280000000000 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS002G003082P05LogY * q11EdgeS002G003082P05LogH0)) + ((2 : Rat) * ((q11EdgeS002G003082P05LogY * q11EdgeS002G003082P05LogP6) / ((1 : Rat) - (q11EdgeS002G003082P05LogY ^ 2))))) + ((q11EdgeS002G003082P05LogUp - q11EdgeS002G003082P05LogDown) / q11EdgeS002G003082P05LogDown)) + ((q11EdgeS002G003082P05LogK : Rat) * L2.hi)) = N3.frac (2301725341064746879379000269161441603569786750243611274366902470522955831527638028090691764318291680439903470226179181493163437477323828326856705706865290094877731818823) (2714789453305883248093552014383945039180658753017451678333497468689944017683208246434833990653219187886341737264885113597819968161793771024952590336000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (2714789453305883248093552014383945039180658753017451678333497468689944017683208246434833990653219187886341737264885113597819968161793771024952590336000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (932217330284 : Int) * 2714789453305883248093552014383945039180658753017451678333497468689944017683208246434833990653219187886341737264885113597819968161793771024952590336000000000000000000000 ≤ (2301725341062593913429660540793709958404158174435135897328501718796174825919348601476474690899510832790490784492815355721420091790634333647605046894321834393761548759737 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1031047691546596563516876010197724153787486962403198162184506886799138155493700613505808821929791691268873608133283112778422587009214564032355050479062616417222799654912 rfl
  have hInt114 : (2301725341062593913429660540793709958404158174435135897328501718796174825919348601476474690899510832790490784492815355721420091790634333647605046894321834393761548759737 : Int) * 1099511627776 < ((932217330284 : Int)+1) * 2714789453305883248093552014383945039180658753017451678333497468689944017683208246434833990653219187886341737264885113597819968161793771024952590336000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1683741761759286684576676004186220885393171790614253516148990581890805862189507632929025168723427496617468129131602000819397381152579206992597539856937383582777200345087 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS002G003082P05LogY * q11EdgeS002G003082P05LogH0)) - ((2 : Rat) * ((q11EdgeS002G003082P05LogY * q11EdgeS002G003082P05LogP6) / ((1 : Rat) - (q11EdgeS002G003082P05LogY ^ 2))))) + ((q11EdgeS002G003082P05LogK : Rat) * L2.lo))) = N3.frac (932217330284) 1099511627776 := root129_rdn_cert (932217330284 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (2714789453305883248093552014383945039180658753017451678333497468689944017683208246434833990653219187886341737264885113597819968161793771024952590336000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((932217330286 : Int)-1) * 2714789453305883248093552014383945039180658753017451678333497468689944017683208246434833990653219187886341737264885113597819968161793771024952590336000000000000000000000 < (2301725341064746879379000269161441603569786750243611274366902470522955831527638028090691764318291680439903470226179181493163437477323828326856705706865290094877731818823 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 683469333745539205453628684620495628004205233693091074786035707157686633338003145565605959695377964457324257192783440448837410310303187535232684813464391808865846427647 rfl
  have hInt118 : (2301725341064746879379000269161441603569786750243611274366902470522955831527638028090691764318291680439903470226179181493163437477323828326856705706865290094877731818823 : Int) * 1099511627776 ≤ (932217330286 : Int) * 2714789453305883248093552014383945039180658753017451678333497468689944017683208246434833990653219187886341737264885113597819968161793771024952590336000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2031320119560344042639923329763449411176453519324360603547461761532257384345205100869228030957841223429017480072101673148982557851490583489719905522535608191134153572352 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS002G003082P05LogY * q11EdgeS002G003082P05LogH0)) + ((2 : Rat) * ((q11EdgeS002G003082P05LogY * q11EdgeS002G003082P05LogP6) / ((1 : Rat) - (q11EdgeS002G003082P05LogY ^ 2))))) + ((q11EdgeS002G003082P05LogUp - q11EdgeS002G003082P05LogDown) / q11EdgeS002G003082P05LogDown)) + ((q11EdgeS002G003082P05LogK : Rat) * L2.hi))) = N3.frac (932217330286) 1099511627776 := root129_rup_cert (932217330286 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS002G003082P05LogPositive.lo = N3.frac (233054332571) (274877906944) := rfl
  have hBridge121 : q11EdgeS002G003082P05LogPositive.hi = N3.frac (466108665143) (549755813888) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (932217330284 : Int) * 274877906944 = (233054332571 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS002G003082P05LogY * q11EdgeS002G003082P05LogH0)) - ((2 : Rat) * ((q11EdgeS002G003082P05LogY * q11EdgeS002G003082P05LogP6) / ((1 : Rat) - (q11EdgeS002G003082P05LogY ^ 2))))) + ((q11EdgeS002G003082P05LogK : Rat) * L2.lo))) = q11EdgeS002G003082P05LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (932217330286 : Int) * 549755813888 = (466108665143 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS002G003082P05LogY * q11EdgeS002G003082P05LogH0)) + ((2 : Rat) * ((q11EdgeS002G003082P05LogY * q11EdgeS002G003082P05LogP6) / ((1 : Rat) - (q11EdgeS002G003082P05LogY ^ 2))))) + ((q11EdgeS002G003082P05LogUp - q11EdgeS002G003082P05LogDown) / q11EdgeS002G003082P05LogDown)) + ((q11EdgeS002G003082P05LogK : Rat) * L2.hi))) = q11EdgeS002G003082P05LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS002G003082P05LogValue : QI := ⟨((233054332571 : Rat) / 274877906944), ((466108665143 : Rat) / 549755813888)⟩
theorem q11EdgeS002G003082P05LogValue_exact : logI q11EdgeS002G003082P05LogArgument = q11EdgeS002G003082P05LogValue := by
  refine q11LogI082_exact q11EdgeS002G003082P05LogArgument q11EdgeS002G003082P05LogK q11EdgeS002G003082P05LogPositive q11EdgeS002G003082P05LogValue q11EdgeS002G003082P05LogK_exact q11EdgeS002G003082P05LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G003082P05LogArgument = N3.frac (919475636789452322860577461534299724482169) (393844761277686341455160678120017506250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (393844761277686341455160678120017506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 393844761277686341455160678120017506249999 rfl
  have hInt7 : (0 : Int) * 393844761277686341455160678120017506250000 < (919475636789452322860577461534299724482169 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 919475636789452322860577461534299724482168 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G003082P05LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G003082P05LogPositive.lo = N3.frac (233054332571) (274877906944) := rfl
  have hBridge10 : q11EdgeS002G003082P05LogPositive.hi = N3.frac (466108665143) (549755813888) := rfl
  have hBridge11 : q11EdgeS002G003082P05LogValue.lo = N3.frac (233054332571) (274877906944) := rfl
  have hBridge12 : q11EdgeS002G003082P05LogValue.hi = N3.frac (466108665143) (549755813888) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (233054332571 : Int) * 274877906944 = (233054332571 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS002G003082P05LogPositive.lo = q11EdgeS002G003082P05LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (466108665143 : Int) * 549755813888 = (466108665143 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS002G003082P05LogPositive.hi = q11EdgeS002G003082P05LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G003082P05AtanMagnitude : Rat := ((954489699870067349237 : Rat) / 91788069112500000000)
def q11EdgeS002G003082P05AtanReduced : Rat := ((91788069112500000000 : Rat) / 954489699870067349237)
def q11EdgeS002G003082P05AtanRatio : Rat := ((91788069112500000000 : Rat) / 954489699870067349237)
def q11EdgeS002G003082P05AtanDown : Rat := ((105734037039 : Rat) / 1099511627776)
def q11EdgeS002G003082P05AtanUp : Rat := ((6608377315 : Rat) / 68719476736)
def q11EdgeS002G003082P05AtanIndex : Nat := 0
theorem q11EdgeS002G003082P05AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G003082P05AtanArgument = q11EdgeS002G003082P05AtanMagnitude := by
  have hBridge1 : q11EdgeS002G003082P05AtanArgument = N3.frac (954489699870067349237) (91788069112500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (91788069112500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 91788069112499999999 rfl
  have hInt5 : (0 : Int) * 91788069112500000000 ≤ (954489699870067349237 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 954489699870067349237 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G003082P05AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G003082P05AtanMagnitude = N3.frac (954489699870067349237) (91788069112500000000) := rfl
  have hInt8 : (91788069112500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (91788069112500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (954489699870067349237 : Int) * 91788069112500000000 = (954489699870067349237 : Int) * 91788069112500000000 := rfl
  have hBridge11 : q11EdgeS002G003082P05AtanArgument = q11EdgeS002G003082P05AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G003082P05AtanReduced_exact : q11AtanPArg082 q11EdgeS002G003082P05AtanMagnitude = q11EdgeS002G003082P05AtanReduced := by
  have hBridge1 : q11EdgeS002G003082P05AtanMagnitude = N3.frac (954489699870067349237) (91788069112500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (91788069112500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 91788069112499999999 rfl
  have hInt5 : (1 : Int) * 91788069112500000000 < (954489699870067349237 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 862701630757567349236 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G003082P05AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (91788069112500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (954489699870067349237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (954489699870067349237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 91788069112500000000 * (954489699870067349237 : Int) = (91788069112500000000 : Int) * 1 * (954489699870067349237 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G003082P05AtanMagnitude) = N3.frac (91788069112500000000) (954489699870067349237) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G003082P05AtanReduced = N3.frac (91788069112500000000) (954489699870067349237) := rfl
  have hInt14 : (954489699870067349237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (954489699870067349237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (91788069112500000000 : Int) * 954489699870067349237 = (91788069112500000000 : Int) * 954489699870067349237 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G003082P05AtanMagnitude) = q11EdgeS002G003082P05AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G003082P05AtanIndex_exact : atIdx q11EdgeS002G003082P05AtanReduced = q11EdgeS002G003082P05AtanIndex := by
  have hBridge1 : q11EdgeS002G003082P05AtanReduced = N3.frac (91788069112500000000) (954489699870067349237) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (954489699870067349237 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 954489699870067349236 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (91788069112500000000 : Int) * 8 < (1 : Int) * 954489699870067349237 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 220185146970067349236 rfl
  have hBridge13 : q11EdgeS002G003082P05AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G003082P05AtanIndex]
theorem q11EdgeS002G003082P05AtanRatio_exact : (q11EdgeS002G003082P05AtanReduced - (q11EdgeS002G003082P05AtanIndex : Rat) / 4) / (1 + q11EdgeS002G003082P05AtanReduced * ((q11EdgeS002G003082P05AtanIndex : Rat) / 4)) = q11EdgeS002G003082P05AtanRatio := by
  have hBridge1 : q11EdgeS002G003082P05AtanReduced = N3.frac (91788069112500000000) (954489699870067349237) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G003082P05AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G003082P05AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G003082P05AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G003082P05AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (954489699870067349237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (954489699870067349237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((91788069112500000000 : Int) * 1 - (0 : Int) * 954489699870067349237) * (954489699870067349237 : Int) = (91788069112500000000 : Int) * 954489699870067349237 * 1 := rfl
  have hBridge16 : (q11EdgeS002G003082P05AtanReduced - ((q11EdgeS002G003082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (91788069112500000000) (954489699870067349237) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (954489699870067349237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (91788069112500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 954489699870067349237 * 1 := rfl
  have hBridge22 : (q11EdgeS002G003082P05AtanReduced * ((q11EdgeS002G003082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G003082P05AtanReduced * ((q11EdgeS002G003082P05AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (954489699870067349237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (954489699870067349237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (91788069112500000000 : Int) * 1 * (954489699870067349237 : Int) = (91788069112500000000 : Int) * 954489699870067349237 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G003082P05AtanReduced - ((q11EdgeS002G003082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G003082P05AtanReduced * ((q11EdgeS002G003082P05AtanIndex : Rat) / (4 : Rat))))) = N3.frac (91788069112500000000) (954489699870067349237) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G003082P05AtanRatio = N3.frac (91788069112500000000) (954489699870067349237) := rfl
  have hInt35 : (954489699870067349237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (954489699870067349237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (91788069112500000000 : Int) * 954489699870067349237 = (91788069112500000000 : Int) * 954489699870067349237 := rfl
  have hBridge38 : ((q11EdgeS002G003082P05AtanReduced - ((q11EdgeS002G003082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G003082P05AtanReduced * ((q11EdgeS002G003082P05AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G003082P05AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G003082P05AtanDown_exact : rdn q11EdgeS002G003082P05AtanRatio = q11EdgeS002G003082P05AtanDown := by
  have hBridge1 : q11EdgeS002G003082P05AtanRatio = N3.frac (91788069112500000000) (954489699870067349237) := rfl
  have hInt2 : 0 < (954489699870067349237 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (105734037039 : Int) * 954489699870067349237 ≤ (91788069112500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 895168077150493610757 rfl
  have hInt4 : (91788069112500000000 : Int) * 1099511627776 < ((105734037039 : Int)+1) * 954489699870067349237 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 59321622719573738479 rfl
  have hBridge5 : (rdn q11EdgeS002G003082P05AtanRatio) = N3.frac (105734037039) 1099511627776 := root129_rdn_cert (105734037039 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G003082P05AtanDown = N3.frac (105734037039) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (105734037039 : Int) * 1099511627776 = (105734037039 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G003082P05AtanRatio) = q11EdgeS002G003082P05AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G003082P05AtanUp_exact : rup q11EdgeS002G003082P05AtanRatio = q11EdgeS002G003082P05AtanUp := by
  have hBridge1 : q11EdgeS002G003082P05AtanRatio = N3.frac (91788069112500000000) (954489699870067349237) := rfl
  have hInt2 : 0 < (954489699870067349237 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((105734037040 : Int)-1) * 954489699870067349237 < (91788069112500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 895168077150493610756 rfl
  have hInt4 : (91788069112500000000 : Int) * 1099511627776 ≤ (105734037040 : Int) * 954489699870067349237 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 59321622719573738480 rfl
  have hBridge5 : (rup q11EdgeS002G003082P05AtanRatio) = N3.frac (105734037040) 1099511627776 := root129_rup_cert (105734037040 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G003082P05AtanUp = N3.frac (6608377315) (68719476736) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (105734037040 : Int) * 68719476736 = (6608377315 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G003082P05AtanRatio) = q11EdgeS002G003082P05AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G003082P05AtanH0 : Rat := ((991118538374714840943802094873595568843673032810837210104430822209220804690986776557305244215431196988354947245795616630397 : Rat) / (385 * 2 ^ 400))
def q11EdgeS002G003082P05AtanH1 : Rat := ((817822037657746221157098569105525975665906005734406613802181857360889707735367533639467145169522409 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS002G003082P05AtanH2 : Rat := ((135154986558114693462338591899403428924596149949015426542047234071149334077 : Rat) / (385 * 2 ^ 240))
def q11EdgeS002G003082P05AtanH3 : Rat := ((15961761052112920961799850328302720125819308174535 : Rat) / (77 * 2 ^ 160))
def q11EdgeS002G003082P05AtanH4 : Rat := ((13197566836463839306780247 : Rat) / (99 * 2 ^ 80))
def q11EdgeS002G003082P05AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G003082P05AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G003082P05AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G003082P05AtanP1 : Rat := ((11179686588564623887521 : Rat) / (1 * 2 ^ 80))
def q11EdgeS002G003082P05AtanP2 : Rat := ((124985392218531717949484688671055326859525441 : Rat) / (1 * 2 ^ 160))
def q11EdgeS002G003082P05AtanP3 : Rat := ((1397297513152008350250217156814433521113510378633585890766621921761 : Rat) / (1 * 2 ^ 240))
def q11EdgeS002G003082P05AtanP4 : Rat := ((15621348268020208912455671773052746624965343936703228612048712058439342769881515726244481 : Rat) / (1 * 2 ^ 320))
def q11EdgeS002G003082P05AtanP5 : Rat := ((174641777727282745278947750464069264214773950223142750575859044497815133518636323564709249366632884467891021601 : Rat) / (1 * 2 ^ 400))
def q11EdgeS002G003082P05AtanP6 : Rat := ((1952440340260786948542829260399270617472197302551404373079593241602989438620212660484086457777398510184888837088616275504528805341121 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS002G003082P05AtanH6_exact : hsum (-q11EdgeS002G003082P05AtanDown ^ 2) 6 0 = q11EdgeS002G003082P05AtanH6 := by
  have hBridge1 : q11EdgeS002G003082P05AtanDown = N3.frac (105734037039) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (105734037039 : Int) * (105734037039 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11179686588564623887521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G003082P05AtanDown * q11EdgeS002G003082P05AtanDown) = N3.frac (11179686588564623887521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G003082P05AtanDown ^ 2) = (q11EdgeS002G003082P05AtanDown * q11EdgeS002G003082P05AtanDown) := pow_two q11EdgeS002G003082P05AtanDown
  have hBridge8 : (q11EdgeS002G003082P05AtanDown ^ 2) = N3.frac (11179686588564623887521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G003082P05AtanDown ^ 2)) = N3.frac (-11179686588564623887521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11179686588564623887521) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G003082P05AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G003082P05AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G003082P05AtanH5_exact : hsum (-q11EdgeS002G003082P05AtanDown ^ 2) 5 1 = q11EdgeS002G003082P05AtanH5 := by
  have hBridge1 : q11EdgeS002G003082P05AtanDown = N3.frac (105734037039) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (105734037039 : Int) * (105734037039 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11179686588564623887521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G003082P05AtanDown * q11EdgeS002G003082P05AtanDown) = N3.frac (11179686588564623887521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G003082P05AtanDown ^ 2) = (q11EdgeS002G003082P05AtanDown * q11EdgeS002G003082P05AtanDown) := pow_two q11EdgeS002G003082P05AtanDown
  have hBridge8 : (q11EdgeS002G003082P05AtanDown ^ 2) = N3.frac (11179686588564623887521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G003082P05AtanDown ^ 2)) = N3.frac (-11179686588564623887521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11179686588564623887521) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G003082P05AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G003082P05AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-11179686588564623887521 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G003082P05AtanDown ^ 2)) * q11EdgeS002G003082P05AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G003082P05AtanDown ^ 2)) * q11EdgeS002G003082P05AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G003082P05AtanDown ^ 2)) * q11EdgeS002G003082P05AtanH6)) = q11EdgeS002G003082P05AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G003082P05AtanDown ^ 2) 5 0 q11EdgeS002G003082P05AtanH6 q11EdgeS002G003082P05AtanH5 q11EdgeS002G003082P05AtanH6_exact hBridge33
private theorem root158SharedFracBridge_eaaf20e49fccedc2 : q11EdgeS002G003082P05AtanH4 = N3.frac (13197566836463839306780247) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G003082P05AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G003082P05AtanH4_exact : hsum (-q11EdgeS002G003082P05AtanDown ^ 2) 4 2 = q11EdgeS002G003082P05AtanH4 := by
  have hBridge1 : q11EdgeS002G003082P05AtanDown = N3.frac (105734037039) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (105734037039 : Int) * (105734037039 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11179686588564623887521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G003082P05AtanDown * q11EdgeS002G003082P05AtanDown) = N3.frac (11179686588564623887521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G003082P05AtanDown ^ 2) = (q11EdgeS002G003082P05AtanDown * q11EdgeS002G003082P05AtanDown) := pow_two q11EdgeS002G003082P05AtanDown
  have hBridge8 : (q11EdgeS002G003082P05AtanDown ^ 2) = N3.frac (11179686588564623887521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G003082P05AtanDown ^ 2)) = N3.frac (-11179686588564623887521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11179686588564623887521) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G003082P05AtanH4 = N3.frac (13197566836463839306780247) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_eaaf20e49fccedc2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G003082P05AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-11179686588564623887521 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-11179686588564623887521 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G003082P05AtanDown ^ 2)) * q11EdgeS002G003082P05AtanH5) = N3.frac (-11179686588564623887521) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-11179686588564623887521 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13197566836463839306780247 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G003082P05AtanDown ^ 2)) * q11EdgeS002G003082P05AtanH5)) = N3.frac (13197566836463839306780247) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13197566836463839306780247 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13197566836463839306780247 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G003082P05AtanDown ^ 2)) * q11EdgeS002G003082P05AtanH5)) = q11EdgeS002G003082P05AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G003082P05AtanDown ^ 2) 4 1 q11EdgeS002G003082P05AtanH5 q11EdgeS002G003082P05AtanH4 q11EdgeS002G003082P05AtanH5_exact hBridge33
private theorem root158SharedFracBridge_81b172c7ae380108 : q11EdgeS002G003082P05AtanH3 = N3.frac (15961761052112920961799850328302720125819308174535) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G003082P05AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G003082P05AtanH3_exact : hsum (-q11EdgeS002G003082P05AtanDown ^ 2) 3 3 = q11EdgeS002G003082P05AtanH3 := by
  have hBridge1 : q11EdgeS002G003082P05AtanDown = N3.frac (105734037039) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (105734037039 : Int) * (105734037039 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11179686588564623887521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G003082P05AtanDown * q11EdgeS002G003082P05AtanDown) = N3.frac (11179686588564623887521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G003082P05AtanDown ^ 2) = (q11EdgeS002G003082P05AtanDown * q11EdgeS002G003082P05AtanDown) := pow_two q11EdgeS002G003082P05AtanDown
  have hBridge8 : (q11EdgeS002G003082P05AtanDown ^ 2) = N3.frac (11179686588564623887521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G003082P05AtanDown ^ 2)) = N3.frac (-11179686588564623887521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11179686588564623887521) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G003082P05AtanH3 = N3.frac (15961761052112920961799850328302720125819308174535) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_81b172c7ae380108
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G003082P05AtanH4 = N3.frac (13197566836463839306780247) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_eaaf20e49fccedc2
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-11179686588564623887521 : Int) * (13197566836463839306780247 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-16393851218144448348668975939484727199421399743 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G003082P05AtanDown ^ 2)) * q11EdgeS002G003082P05AtanH4) = N3.frac (-16393851218144448348668975939484727199421399743) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-16393851218144448348668975939484727199421399743 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (15961761052112920961799850328302720125819308174535 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G003082P05AtanDown ^ 2)) * q11EdgeS002G003082P05AtanH4)) = N3.frac (15961761052112920961799850328302720125819308174535) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (15961761052112920961799850328302720125819308174535 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (15961761052112920961799850328302720125819308174535 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G003082P05AtanDown ^ 2)) * q11EdgeS002G003082P05AtanH4)) = q11EdgeS002G003082P05AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G003082P05AtanDown ^ 2) 3 2 q11EdgeS002G003082P05AtanH4 q11EdgeS002G003082P05AtanH3 q11EdgeS002G003082P05AtanH4_exact hBridge33
private theorem root158SharedFracBridge_510cb9bee856ea02 : q11EdgeS002G003082P05AtanH2 = N3.frac (135154986558114693462338591899403428924596149949015426542047234071149334077) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G003082P05AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G003082P05AtanH2_exact : hsum (-q11EdgeS002G003082P05AtanDown ^ 2) 2 4 = q11EdgeS002G003082P05AtanH2 := by
  have hBridge1 : q11EdgeS002G003082P05AtanDown = N3.frac (105734037039) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (105734037039 : Int) * (105734037039 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11179686588564623887521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G003082P05AtanDown * q11EdgeS002G003082P05AtanDown) = N3.frac (11179686588564623887521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G003082P05AtanDown ^ 2) = (q11EdgeS002G003082P05AtanDown * q11EdgeS002G003082P05AtanDown) := pow_two q11EdgeS002G003082P05AtanDown
  have hBridge8 : (q11EdgeS002G003082P05AtanDown ^ 2) = N3.frac (11179686588564623887521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G003082P05AtanDown ^ 2)) = N3.frac (-11179686588564623887521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11179686588564623887521) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G003082P05AtanH2 = N3.frac (135154986558114693462338591899403428924596149949015426542047234071149334077) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_510cb9bee856ea02
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G003082P05AtanH3 = N3.frac (15961761052112920961799850328302720125819308174535) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_81b172c7ae380108
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-11179686588564623887521 : Int) * (15961761052112920961799850328302720125819308174535 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-178447485964179983115063131560259358824022022081446646663288685676477735 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G003082P05AtanDown ^ 2)) * q11EdgeS002G003082P05AtanH3) = N3.frac (-178447485964179983115063131560259358824022022081446646663288685676477735) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-178447485964179983115063131560259358824022022081446646663288685676477735 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135154986558114693462338591899403428924596149949015426542047234071149334077 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G003082P05AtanDown ^ 2)) * q11EdgeS002G003082P05AtanH3)) = N3.frac (135154986558114693462338591899403428924596149949015426542047234071149334077) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135154986558114693462338591899403428924596149949015426542047234071149334077 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135154986558114693462338591899403428924596149949015426542047234071149334077 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G003082P05AtanDown ^ 2)) * q11EdgeS002G003082P05AtanH3)) = q11EdgeS002G003082P05AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G003082P05AtanDown ^ 2) 2 3 q11EdgeS002G003082P05AtanH3 q11EdgeS002G003082P05AtanH2 q11EdgeS002G003082P05AtanH3_exact hBridge33
private theorem root158SharedFracBridge_20676041b90dd460 : q11EdgeS002G003082P05AtanH1 = N3.frac (817822037657746221157098569105525975665906005734406613802181857360889707735367533639467145169522409) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G003082P05AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G003082P05AtanH1_exact : hsum (-q11EdgeS002G003082P05AtanDown ^ 2) 1 5 = q11EdgeS002G003082P05AtanH1 := by
  have hBridge1 : q11EdgeS002G003082P05AtanDown = N3.frac (105734037039) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (105734037039 : Int) * (105734037039 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11179686588564623887521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G003082P05AtanDown * q11EdgeS002G003082P05AtanDown) = N3.frac (11179686588564623887521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G003082P05AtanDown ^ 2) = (q11EdgeS002G003082P05AtanDown * q11EdgeS002G003082P05AtanDown) := pow_two q11EdgeS002G003082P05AtanDown
  have hBridge8 : (q11EdgeS002G003082P05AtanDown ^ 2) = N3.frac (11179686588564623887521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G003082P05AtanDown ^ 2)) = N3.frac (-11179686588564623887521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11179686588564623887521) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G003082P05AtanH1 = N3.frac (817822037657746221157098569105525975665906005734406613802181857360889707735367533639467145169522409) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_20676041b90dd460
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G003082P05AtanH2 = N3.frac (135154986558114693462338591899403428924596149949015426542047234071149334077) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_510cb9bee856ea02
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-11179686588564623887521 : Int) * (135154986558114693462338591899403428924596149949015426542047234071149334077 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-1510990390601386854994929256583862818711745124301567542476387216888295563393026039791086100353117 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G003082P05AtanDown ^ 2)) * q11EdgeS002G003082P05AtanH2) = N3.frac (-1510990390601386854994929256583862818711745124301567542476387216888295563393026039791086100353117) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-1510990390601386854994929256583862818711745124301567542476387216888295563393026039791086100353117 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (817822037657746221157098569105525975665906005734406613802181857360889707735367533639467145169522409 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G003082P05AtanDown ^ 2)) * q11EdgeS002G003082P05AtanH2)) = N3.frac (817822037657746221157098569105525975665906005734406613802181857360889707735367533639467145169522409) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (817822037657746221157098569105525975665906005734406613802181857360889707735367533639467145169522409 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (817822037657746221157098569105525975665906005734406613802181857360889707735367533639467145169522409 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G003082P05AtanDown ^ 2)) * q11EdgeS002G003082P05AtanH2)) = q11EdgeS002G003082P05AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G003082P05AtanDown ^ 2) 1 4 q11EdgeS002G003082P05AtanH2 q11EdgeS002G003082P05AtanH1 q11EdgeS002G003082P05AtanH2_exact hBridge33
private theorem root158SharedFracBridge_1005321a2c077f06 : q11EdgeS002G003082P05AtanH0 = N3.frac (991118538374714840943802094873595568843673032810837210104430822209220804690986776557305244215431196988354947245795616630397) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G003082P05AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G003082P05AtanH0_exact : hsum (-q11EdgeS002G003082P05AtanDown ^ 2) 0 6 = q11EdgeS002G003082P05AtanH0 := by
  have hBridge1 : q11EdgeS002G003082P05AtanDown = N3.frac (105734037039) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (105734037039 : Int) * (105734037039 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11179686588564623887521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G003082P05AtanDown * q11EdgeS002G003082P05AtanDown) = N3.frac (11179686588564623887521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G003082P05AtanDown ^ 2) = (q11EdgeS002G003082P05AtanDown * q11EdgeS002G003082P05AtanDown) := pow_two q11EdgeS002G003082P05AtanDown
  have hBridge8 : (q11EdgeS002G003082P05AtanDown ^ 2) = N3.frac (11179686588564623887521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G003082P05AtanDown ^ 2)) = N3.frac (-11179686588564623887521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11179686588564623887521) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G003082P05AtanH0 = N3.frac (991118538374714840943802094873595568843673032810837210104430822209220804690986776557305244215431196988354947245795616630397) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_1005321a2c077f06
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G003082P05AtanH1 = N3.frac (817822037657746221157098569105525975665906005734406613802181857360889707735367533639467145169522409) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_20676041b90dd460
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-11179686588564623887521 : Int) * (817822037657746221157098569105525975665906005734406613802181857360889707735367533639467145169522409 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-3047664688744966073726786347564002773263697428413842335373030058928529785497083375108216797421868114467773963712168319363 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G003082P05AtanDown ^ 2)) * q11EdgeS002G003082P05AtanH1) = N3.frac (-3047664688744966073726786347564002773263697428413842335373030058928529785497083375108216797421868114467773963712168319363) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-3047664688744966073726786347564002773263697428413842335373030058928529785497083375108216797421868114467773963712168319363 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (991118538374714840943802094873595568843673032810837210104430822209220804690986776557305244215431196988354947245795616630397 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G003082P05AtanDown ^ 2)) * q11EdgeS002G003082P05AtanH1)) = N3.frac (991118538374714840943802094873595568843673032810837210104430822209220804690986776557305244215431196988354947245795616630397) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (991118538374714840943802094873595568843673032810837210104430822209220804690986776557305244215431196988354947245795616630397 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (991118538374714840943802094873595568843673032810837210104430822209220804690986776557305244215431196988354947245795616630397 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G003082P05AtanDown ^ 2)) * q11EdgeS002G003082P05AtanH1)) = q11EdgeS002G003082P05AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G003082P05AtanDown ^ 2) 0 5 q11EdgeS002G003082P05AtanH1 q11EdgeS002G003082P05AtanH0 q11EdgeS002G003082P05AtanH1_exact hBridge33
theorem q11EdgeS002G003082P05AtanP0_exact : (q11EdgeS002G003082P05AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G003082P05AtanP0 := by
  have hBridge1 : q11EdgeS002G003082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G003082P05AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_268dd2a52e9b1819 : q11EdgeS002G003082P05AtanP1 = N3.frac (11179686588564623887521) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G003082P05AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G003082P05AtanP1_exact : (q11EdgeS002G003082P05AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G003082P05AtanP1 := by
  have hBridge1 : q11EdgeS002G003082P05AtanP1 = N3.frac (11179686588564623887521) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_268dd2a52e9b1819
  have hBridge2 : q11EdgeS002G003082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G003082P05AtanDown = N3.frac (105734037039) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (105734037039 : Int) * (105734037039 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11179686588564623887521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G003082P05AtanDown * q11EdgeS002G003082P05AtanDown) = N3.frac (11179686588564623887521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G003082P05AtanDown ^ 2) = (q11EdgeS002G003082P05AtanDown * q11EdgeS002G003082P05AtanDown) := pow_two q11EdgeS002G003082P05AtanDown
  have hBridge10 : (q11EdgeS002G003082P05AtanDown ^ 2) = N3.frac (11179686588564623887521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (11179686588564623887521 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11179686588564623887521 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G003082P05AtanP0 * (q11EdgeS002G003082P05AtanDown ^ 2)) = N3.frac (11179686588564623887521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11179686588564623887521 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (11179686588564623887521 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G003082P05AtanP0 * (q11EdgeS002G003082P05AtanDown ^ 2)) = q11EdgeS002G003082P05AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G003082P05AtanDown ^ 2) 0 q11EdgeS002G003082P05AtanP0 q11EdgeS002G003082P05AtanP1 q11EdgeS002G003082P05AtanP0_exact hBridge19
private theorem root158SharedFracBridge_996cf60ed777bc6f : q11EdgeS002G003082P05AtanP2 = N3.frac (124985392218531717949484688671055326859525441) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G003082P05AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G003082P05AtanP2_exact : (q11EdgeS002G003082P05AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G003082P05AtanP2 := by
  have hBridge1 : q11EdgeS002G003082P05AtanP2 = N3.frac (124985392218531717949484688671055326859525441) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_996cf60ed777bc6f
  have hBridge2 : q11EdgeS002G003082P05AtanP1 = N3.frac (11179686588564623887521) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_268dd2a52e9b1819
  have hBridge3 : q11EdgeS002G003082P05AtanDown = N3.frac (105734037039) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (105734037039 : Int) * (105734037039 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11179686588564623887521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G003082P05AtanDown * q11EdgeS002G003082P05AtanDown) = N3.frac (11179686588564623887521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G003082P05AtanDown ^ 2) = (q11EdgeS002G003082P05AtanDown * q11EdgeS002G003082P05AtanDown) := pow_two q11EdgeS002G003082P05AtanDown
  have hBridge10 : (q11EdgeS002G003082P05AtanDown ^ 2) = N3.frac (11179686588564623887521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (11179686588564623887521 : Int) * (11179686588564623887521 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (124985392218531717949484688671055326859525441 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G003082P05AtanP1 * (q11EdgeS002G003082P05AtanDown ^ 2)) = N3.frac (124985392218531717949484688671055326859525441) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (124985392218531717949484688671055326859525441 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (124985392218531717949484688671055326859525441 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G003082P05AtanP1 * (q11EdgeS002G003082P05AtanDown ^ 2)) = q11EdgeS002G003082P05AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G003082P05AtanDown ^ 2) 1 q11EdgeS002G003082P05AtanP1 q11EdgeS002G003082P05AtanP2 q11EdgeS002G003082P05AtanP1_exact hBridge19
private theorem root158SharedFracBridge_cecfb6a7cda56868 : q11EdgeS002G003082P05AtanP3 = N3.frac (1397297513152008350250217156814433521113510378633585890766621921761) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G003082P05AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G003082P05AtanP3_exact : (q11EdgeS002G003082P05AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G003082P05AtanP3 := by
  have hBridge1 : q11EdgeS002G003082P05AtanP3 = N3.frac (1397297513152008350250217156814433521113510378633585890766621921761) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_cecfb6a7cda56868
  have hBridge2 : q11EdgeS002G003082P05AtanP2 = N3.frac (124985392218531717949484688671055326859525441) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_996cf60ed777bc6f
  have hBridge3 : q11EdgeS002G003082P05AtanDown = N3.frac (105734037039) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (105734037039 : Int) * (105734037039 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11179686588564623887521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G003082P05AtanDown * q11EdgeS002G003082P05AtanDown) = N3.frac (11179686588564623887521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G003082P05AtanDown ^ 2) = (q11EdgeS002G003082P05AtanDown * q11EdgeS002G003082P05AtanDown) := pow_two q11EdgeS002G003082P05AtanDown
  have hBridge10 : (q11EdgeS002G003082P05AtanDown ^ 2) = N3.frac (11179686588564623887521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (124985392218531717949484688671055326859525441 : Int) * (11179686588564623887521 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (1397297513152008350250217156814433521113510378633585890766621921761 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G003082P05AtanP2 * (q11EdgeS002G003082P05AtanDown ^ 2)) = N3.frac (1397297513152008350250217156814433521113510378633585890766621921761) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1397297513152008350250217156814433521113510378633585890766621921761 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (1397297513152008350250217156814433521113510378633585890766621921761 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G003082P05AtanP2 * (q11EdgeS002G003082P05AtanDown ^ 2)) = q11EdgeS002G003082P05AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G003082P05AtanDown ^ 2) 2 q11EdgeS002G003082P05AtanP2 q11EdgeS002G003082P05AtanP3 q11EdgeS002G003082P05AtanP2_exact hBridge19
private theorem root158SharedFracBridge_13d2ad8cfb0442cd : q11EdgeS002G003082P05AtanP4 = N3.frac (15621348268020208912455671773052746624965343936703228612048712058439342769881515726244481) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G003082P05AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G003082P05AtanP4_exact : (q11EdgeS002G003082P05AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G003082P05AtanP4 := by
  have hBridge1 : q11EdgeS002G003082P05AtanP4 = N3.frac (15621348268020208912455671773052746624965343936703228612048712058439342769881515726244481) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_13d2ad8cfb0442cd
  have hBridge2 : q11EdgeS002G003082P05AtanP3 = N3.frac (1397297513152008350250217156814433521113510378633585890766621921761) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_cecfb6a7cda56868
  have hBridge3 : q11EdgeS002G003082P05AtanDown = N3.frac (105734037039) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (105734037039 : Int) * (105734037039 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11179686588564623887521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G003082P05AtanDown * q11EdgeS002G003082P05AtanDown) = N3.frac (11179686588564623887521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G003082P05AtanDown ^ 2) = (q11EdgeS002G003082P05AtanDown * q11EdgeS002G003082P05AtanDown) := pow_two q11EdgeS002G003082P05AtanDown
  have hBridge10 : (q11EdgeS002G003082P05AtanDown ^ 2) = N3.frac (11179686588564623887521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1397297513152008350250217156814433521113510378633585890766621921761 : Int) * (11179686588564623887521 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (15621348268020208912455671773052746624965343936703228612048712058439342769881515726244481 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G003082P05AtanP3 * (q11EdgeS002G003082P05AtanDown ^ 2)) = N3.frac (15621348268020208912455671773052746624965343936703228612048712058439342769881515726244481) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (15621348268020208912455671773052746624965343936703228612048712058439342769881515726244481 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (15621348268020208912455671773052746624965343936703228612048712058439342769881515726244481 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G003082P05AtanP3 * (q11EdgeS002G003082P05AtanDown ^ 2)) = q11EdgeS002G003082P05AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G003082P05AtanDown ^ 2) 3 q11EdgeS002G003082P05AtanP3 q11EdgeS002G003082P05AtanP4 q11EdgeS002G003082P05AtanP3_exact hBridge19
private theorem root158SharedFracBridge_3a04a85b7197cfaa : q11EdgeS002G003082P05AtanP5 = N3.frac (174641777727282745278947750464069264214773950223142750575859044497815133518636323564709249366632884467891021601) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G003082P05AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G003082P05AtanP5_exact : (q11EdgeS002G003082P05AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G003082P05AtanP5 := by
  have hBridge1 : q11EdgeS002G003082P05AtanP5 = N3.frac (174641777727282745278947750464069264214773950223142750575859044497815133518636323564709249366632884467891021601) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_3a04a85b7197cfaa
  have hBridge2 : q11EdgeS002G003082P05AtanP4 = N3.frac (15621348268020208912455671773052746624965343936703228612048712058439342769881515726244481) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_13d2ad8cfb0442cd
  have hBridge3 : q11EdgeS002G003082P05AtanDown = N3.frac (105734037039) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (105734037039 : Int) * (105734037039 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11179686588564623887521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G003082P05AtanDown * q11EdgeS002G003082P05AtanDown) = N3.frac (11179686588564623887521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G003082P05AtanDown ^ 2) = (q11EdgeS002G003082P05AtanDown * q11EdgeS002G003082P05AtanDown) := pow_two q11EdgeS002G003082P05AtanDown
  have hBridge10 : (q11EdgeS002G003082P05AtanDown ^ 2) = N3.frac (11179686588564623887521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (15621348268020208912455671773052746624965343936703228612048712058439342769881515726244481 : Int) * (11179686588564623887521 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (174641777727282745278947750464069264214773950223142750575859044497815133518636323564709249366632884467891021601 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G003082P05AtanP4 * (q11EdgeS002G003082P05AtanDown ^ 2)) = N3.frac (174641777727282745278947750464069264214773950223142750575859044497815133518636323564709249366632884467891021601) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (174641777727282745278947750464069264214773950223142750575859044497815133518636323564709249366632884467891021601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (174641777727282745278947750464069264214773950223142750575859044497815133518636323564709249366632884467891021601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G003082P05AtanP4 * (q11EdgeS002G003082P05AtanDown ^ 2)) = q11EdgeS002G003082P05AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G003082P05AtanDown ^ 2) 4 q11EdgeS002G003082P05AtanP4 q11EdgeS002G003082P05AtanP5 q11EdgeS002G003082P05AtanP4_exact hBridge19
private theorem root158SharedFracBridge_533fc4ebf7d90c89 : q11EdgeS002G003082P05AtanP6 = N3.frac (1952440340260786948542829260399270617472197302551404373079593241602989438620212660484086457777398510184888837088616275504528805341121) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS002G003082P05AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G003082P05AtanP6_exact : (q11EdgeS002G003082P05AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G003082P05AtanP6 := by
  have hBridge1 : q11EdgeS002G003082P05AtanP6 = N3.frac (1952440340260786948542829260399270617472197302551404373079593241602989438620212660484086457777398510184888837088616275504528805341121) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_533fc4ebf7d90c89
  have hBridge2 : q11EdgeS002G003082P05AtanP5 = N3.frac (174641777727282745278947750464069264214773950223142750575859044497815133518636323564709249366632884467891021601) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_3a04a85b7197cfaa
  have hBridge3 : q11EdgeS002G003082P05AtanDown = N3.frac (105734037039) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (105734037039 : Int) * (105734037039 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11179686588564623887521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G003082P05AtanDown * q11EdgeS002G003082P05AtanDown) = N3.frac (11179686588564623887521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G003082P05AtanDown ^ 2) = (q11EdgeS002G003082P05AtanDown * q11EdgeS002G003082P05AtanDown) := pow_two q11EdgeS002G003082P05AtanDown
  have hBridge10 : (q11EdgeS002G003082P05AtanDown ^ 2) = N3.frac (11179686588564623887521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (174641777727282745278947750464069264214773950223142750575859044497815133518636323564709249366632884467891021601 : Int) * (11179686588564623887521 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (1952440340260786948542829260399270617472197302551404373079593241602989438620212660484086457777398510184888837088616275504528805341121 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G003082P05AtanP5 * (q11EdgeS002G003082P05AtanDown ^ 2)) = N3.frac (1952440340260786948542829260399270617472197302551404373079593241602989438620212660484086457777398510184888837088616275504528805341121) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1952440340260786948542829260399270617472197302551404373079593241602989438620212660484086457777398510184888837088616275504528805341121 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (1952440340260786948542829260399270617472197302551404373079593241602989438620212660484086457777398510184888837088616275504528805341121 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G003082P05AtanP5 * (q11EdgeS002G003082P05AtanDown ^ 2)) = q11EdgeS002G003082P05AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G003082P05AtanDown ^ 2) 5 q11EdgeS002G003082P05AtanP5 q11EdgeS002G003082P05AtanP6 q11EdgeS002G003082P05AtanP5_exact hBridge19
def q11EdgeS002G003082P05AtanSeries : QI := ⟨((1646961394562147172072810440793811760085794464681283126725971255664803385650773905436106107489858834740561391169322353736873965355340532732354757966108571414289 : Rat) / (5005 * 2 ^ 520)), ((1646961394577930481904567232205681770998903882322210080506817764555825657734151973500896904863084181255875638083020860917516501053385829490009054825876264898799 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS002G003082P05AtanShifted : QI := ⟨((1646961394562147172072810440793811760085794464681283126725971255664803385650773905436106107489858834740561391169322353736873965355340532732354757966108571414289 : Rat) / (5005 * 2 ^ 520)), ((1646961394577930481904567232205681770998903882322210080506817764555825657734151973500896904863084181255875638083020860917516501053385829490009054825876264898799 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS002G003082P05AtanPositive : QI := ⟨((483283881656690313447935847026983355595784154430209154550925429722951743085768825614397565541555220632387914980206087568040119995156538118417339228798749823279481319704156173 : Rat) / (95462799072265625 * 2 ^ 520)), ((483283881656991356193862753081179794670716642898177768870000638731818346575042398385428943457042291056801553560861661552182346324851881154951530088299904684543039374227482611 : Rat) / (95462799072265625 * 2 ^ 520))⟩
def q11EdgeS002G003082P05AtanValue : QI := ⟨((810849460977 : Rat) / 549755813888), ((405424730489 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_9b4729f08307b89d : q11EdgeS002G003082P05AtanSeries.lo = N3.frac (1646961394562147172072810440793811760085794464681283126725971255664803385650773905436106107489858834740561391169322353736873965355340532732354757966108571414289) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G003082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2501056e2ec8d345 : q11EdgeS002G003082P05AtanSeries.hi = N3.frac (1646961394577930481904567232205681770998903882322210080506817764555825657734151973500896904863084181255875638083020860917516501053385829490009054825876264898799) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G003082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G003082P05AtanSeries_exact : atser q11EdgeS002G003082P05AtanRatio = q11EdgeS002G003082P05AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G003082P05AtanRatio q11EdgeS002G003082P05AtanDown q11EdgeS002G003082P05AtanUp q11EdgeS002G003082P05AtanH0 q11EdgeS002G003082P05AtanP6 q11EdgeS002G003082P05AtanSeries
    q11EdgeS002G003082P05AtanDown_exact q11EdgeS002G003082P05AtanUp_exact q11EdgeS002G003082P05AtanH0_exact q11EdgeS002G003082P05AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G003082P05AtanDown = N3.frac (105734037039) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G003082P05AtanUp = N3.frac (6608377315) (68719476736) := rfl
  have hBridge6 : q11EdgeS002G003082P05AtanH0 = N3.frac (991118538374714840943802094873595568843673032810837210104430822209220804690986776557305244215431196988354947245795616630397) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_1005321a2c077f06
  have hBridge7 : q11EdgeS002G003082P05AtanP6 = N3.frac (1952440340260786948542829260399270617472197302551404373079593241602989438620212660484086457777398510184888837088616275504528805341121) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_533fc4ebf7d90c89
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (105734037039 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 105734037039 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G003082P05AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (105734037039 : Int) * (991118538374714840943802094873595568843673032810837210104430822209220804690986776557305244215431196988354947245795616630397 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (104794964246551641853414964416850545899223198852026523853781313613482976370526180781969329597903342677722827243765844765822240771274483 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G003082P05AtanDown * q11EdgeS002G003082P05AtanH0) = N3.frac (104794964246551641853414964416850545899223198852026523853781313613482976370526180781969329597903342677722827243765844765822240771274483) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (105734037039 : Int) * (1952440340260786948542829260399270617472197302551404373079593241602989438620212660484086457777398510184888837088616275504528805341121 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (206439399253571810136515296096909455396389710140686079184664286302704561036195382497681129196713763692952455038825390199454077116180508843780719 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G003082P05AtanDown * q11EdgeS002G003082P05AtanP6) = N3.frac (206439399253571810136515296096909455396389710140686079184664286302704561036195382497681129196713763692952455038825390199454077116180508843780719) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (206439399253571810136515296096909455396389710140686079184664286302704561036195382497681129196713763692952455038825390199454077116180508843780719 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (206439399253571810136515296096909455396389710140686079184664286302704561036195382497681129196713763692952455038825390199454077116180508843780719 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G003082P05AtanDown * q11EdgeS002G003082P05AtanP6) / (13 : Rat)) = N3.frac (206439399253571810136515296096909455396389710140686079184664286302704561036195382497681129196713763692952455038825390199454077116180508843780719) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((104794964246551641853414964416850545899223198852026523853781313613482976370526180781969329597903342677722827243765844765822240771274483 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (206439399253571810136515296096909455396389710140686079184664286302704561036195382497681129196713763692952455038825390199454077116180508843780719 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1646961394562147172072810440793811760085794464681283126725971255664803385650773905436106107489858834740561391169322353736873965355340532732354757966108571414289 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G003082P05AtanDown * q11EdgeS002G003082P05AtanH0) - ((q11EdgeS002G003082P05AtanDown * q11EdgeS002G003082P05AtanP6) / (13 : Rat))) = N3.frac (1646961394562147172072810440793811760085794464681283126725971255664803385650773905436106107489858834740561391169322353736873965355340532732354757966108571414289) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((104794964246551641853414964416850545899223198852026523853781313613482976370526180781969329597903342677722827243765844765822240771274483 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (206439399253571810136515296096909455396389710140686079184664286302704561036195382497681129196713763692952455038825390199454077116180508843780719 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1646961394562306130410235691087616876863789084961938346802779583945775577151226987948103977934382049210042860767365927127253860905794112371734216957918282567919 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G003082P05AtanDown * q11EdgeS002G003082P05AtanH0) + ((q11EdgeS002G003082P05AtanDown * q11EdgeS002G003082P05AtanP6) / (13 : Rat))) = N3.frac (1646961394562306130410235691087616876863789084961938346802779583945775577151226987948103977934382049210042860767365927127253860905794112371734216957918282567919) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((6608377315 : Int) * 1099511627776 - (105734037039 : Int) * 68719476736) * (1099511627776 : Int) = (1 : Int) * 68719476736 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS002G003082P05AtanUp - q11EdgeS002G003082P05AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((1646961394562306130410235691087616876863789084961938346802779583945775577151226987948103977934382049210042860767365927127253860905794112371734216957918282567919 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1646961394577930481904567232205681770998903882322210080506817764555825657734151973500896904863084181255875638083020860917516501053385829490009054825876264898799 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G003082P05AtanDown * q11EdgeS002G003082P05AtanH0) + ((q11EdgeS002G003082P05AtanDown * q11EdgeS002G003082P05AtanP6) / (13 : Rat))) + (q11EdgeS002G003082P05AtanUp - q11EdgeS002G003082P05AtanDown)) = N3.frac (1646961394577930481904567232205681770998903882322210080506817764555825657734151973500896904863084181255875638083020860917516501053385829490009054825876264898799) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G003082P05AtanSeries.lo = N3.frac (1646961394562147172072810440793811760085794464681283126725971255664803385650773905436106107489858834740561391169322353736873965355340532732354757966108571414289) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9b4729f08307b89d
  have hBridge52 : q11EdgeS002G003082P05AtanSeries.hi = N3.frac (1646961394577930481904567232205681770998903882322210080506817764555825657734151973500896904863084181255875638083020860917516501053385829490009054825876264898799) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2501056e2ec8d345
  have hInt53 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (1646961394562147172072810440793811760085794464681283126725971255664803385650773905436106107489858834740561391169322353736873965355340532732354757966108571414289 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1646961394562147172072810440793811760085794464681283126725971255664803385650773905436106107489858834740561391169322353736873965355340532732354757966108571414289 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G003082P05AtanDown * q11EdgeS002G003082P05AtanH0) - ((q11EdgeS002G003082P05AtanDown * q11EdgeS002G003082P05AtanP6) / (13 : Rat))) = q11EdgeS002G003082P05AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (1646961394577930481904567232205681770998903882322210080506817764555825657734151973500896904863084181255875638083020860917516501053385829490009054825876264898799 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1646961394577930481904567232205681770998903882322210080506817764555825657734151973500896904863084181255875638083020860917516501053385829490009054825876264898799 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G003082P05AtanDown * q11EdgeS002G003082P05AtanH0) + ((q11EdgeS002G003082P05AtanDown * q11EdgeS002G003082P05AtanP6) / (13 : Rat))) + (q11EdgeS002G003082P05AtanUp - q11EdgeS002G003082P05AtanDown)) = q11EdgeS002G003082P05AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_bdc31f9ef3a3b007 : q11EdgeS002G003082P05AtanShifted.lo = N3.frac (1646961394562147172072810440793811760085794464681283126725971255664803385650773905436106107489858834740561391169322353736873965355340532732354757966108571414289) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G003082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0e60abac95440e9d : q11EdgeS002G003082P05AtanShifted.hi = N3.frac (1646961394577930481904567232205681770998903882322210080506817764555825657734151973500896904863084181255875638083020860917516501053385829490009054825876264898799) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G003082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G003082P05AtanShifted_exact : atanS q11EdgeS002G003082P05AtanReduced = q11EdgeS002G003082P05AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G003082P05AtanReduced q11EdgeS002G003082P05AtanRatio q11EdgeS002G003082P05AtanIndex q11EdgeS002G003082P05AtanSeries q11EdgeS002G003082P05AtanShifted
    q11EdgeS002G003082P05AtanIndex_exact q11EdgeS002G003082P05AtanRatio_exact q11EdgeS002G003082P05AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G003082P05AtanSeries.lo = N3.frac (1646961394562147172072810440793811760085794464681283126725971255664803385650773905436106107489858834740561391169322353736873965355340532732354757966108571414289) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9b4729f08307b89d
  have hBridge5 : q11EdgeS002G003082P05AtanSeries.hi = N3.frac (1646961394577930481904567232205681770998903882322210080506817764555825657734151973500896904863084181255875638083020860917516501053385829490009054825876264898799) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2501056e2ec8d345
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (1646961394562147172072810440793811760085794464681283126725971255664803385650773905436106107489858834740561391169322353736873965355340532732354757966108571414289 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1646961394562147172072810440793811760085794464681283126725971255664803385650773905436106107489858834740561391169322353736873965355340532732354757966108571414289 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G003082P05AtanSeries.lo) = N3.frac (1646961394562147172072810440793811760085794464681283126725971255664803385650773905436106107489858834740561391169322353736873965355340532732354757966108571414289) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (1646961394577930481904567232205681770998903882322210080506817764555825657734151973500896904863084181255875638083020860917516501053385829490009054825876264898799 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1646961394577930481904567232205681770998903882322210080506817764555825657734151973500896904863084181255875638083020860917516501053385829490009054825876264898799 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G003082P05AtanSeries.hi) = N3.frac (1646961394577930481904567232205681770998903882322210080506817764555825657734151973500896904863084181255875638083020860917516501053385829490009054825876264898799) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G003082P05AtanShifted.lo = N3.frac (1646961394562147172072810440793811760085794464681283126725971255664803385650773905436106107489858834740561391169322353736873965355340532732354757966108571414289) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bdc31f9ef3a3b007
  have hBridge17 : q11EdgeS002G003082P05AtanShifted.hi = N3.frac (1646961394577930481904567232205681770998903882322210080506817764555825657734151973500896904863084181255875638083020860917516501053385829490009054825876264898799) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0e60abac95440e9d
  have hInt18 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (1646961394562147172072810440793811760085794464681283126725971255664803385650773905436106107489858834740561391169322353736873965355340532732354757966108571414289 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1646961394562147172072810440793811760085794464681283126725971255664803385650773905436106107489858834740561391169322353736873965355340532732354757966108571414289 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G003082P05AtanSeries.lo) = q11EdgeS002G003082P05AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (1646961394577930481904567232205681770998903882322210080506817764555825657734151973500896904863084181255875638083020860917516501053385829490009054825876264898799 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1646961394577930481904567232205681770998903882322210080506817764555825657734151973500896904863084181255875638083020860917516501053385829490009054825876264898799 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G003082P05AtanSeries.hi) = q11EdgeS002G003082P05AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G003082P05AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_d673ff398c99adb3 : q11EdgeS002G003082P05AtanPositive.lo = N3.frac (483283881656690313447935847026983355595784154430209154550925429722951743085768825614397565541555220632387914980206087568040119995156538118417339228798749823279481319704156173) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G003082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6bbbcd70824cb389 : q11EdgeS002G003082P05AtanPositive.hi = N3.frac (483283881656991356193862753081179794670716642898177768870000638731818346575042398385428943457042291056801553560861661552182346324851881154951530088299904684543039374227482611) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G003082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G003082P05AtanPositive_exact : atanP q11EdgeS002G003082P05AtanMagnitude = q11EdgeS002G003082P05AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G003082P05AtanMagnitude q11EdgeS002G003082P05AtanReduced q11EdgeS002G003082P05AtanShifted q11EdgeS002G003082P05AtanPositive
    q11EdgeS002G003082P05AtanReduced_exact q11EdgeS002G003082P05AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G003082P05AtanMagnitude = N3.frac (954489699870067349237) (91788069112500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (91788069112500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 91788069112499999999 rfl
  have hInt7 : (1 : Int) * 91788069112500000000 < (954489699870067349237 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 862701630757567349236 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G003082P05AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G003082P05AtanShifted.lo = N3.frac (1646961394562147172072810440793811760085794464681283126725971255664803385650773905436106107489858834740561391169322353736873965355340532732354757966108571414289) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bdc31f9ef3a3b007
  have hBridge24 : q11EdgeS002G003082P05AtanShifted.hi = N3.frac (1646961394577930481904567232205681770998903882322210080506817764555825657734151973500896904863084181255875638083020860917516501053385829490009054825876264898799) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0e60abac95440e9d
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (1646961394577930481904567232205681770998903882322210080506817764555825657734151973500896904863084181255875638083020860917516501053385829490009054825876264898799 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (483283881656690313447935847026983355595784154430209154550925429722951743085768825614397565541555220632387914980206087568040119995156538118417339228798749823279481319704156173 : Int) * 100000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G003082P05AtanShifted.hi) = N3.frac (483283881656690313447935847026983355595784154430209154550925429722951743085768825614397565541555220632387914980206087568040119995156538118417339228798749823279481319704156173) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (1646961394562147172072810440793811760085794464681283126725971255664803385650773905436106107489858834740561391169322353736873965355340532732354757966108571414289 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (483283881656991356193862753081179794670716642898177768870000638731818346575042398385428943457042291056801553560861661552182346324851881154951530088299904684543039374227482611 : Int) * 200000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G003082P05AtanShifted.lo) = N3.frac (483283881656991356193862753081179794670716642898177768870000638731818346575042398385428943457042291056801553560861661552182346324851881154951530088299904684543039374227482611) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G003082P05AtanPositive.lo = N3.frac (483283881656690313447935847026983355595784154430209154550925429722951743085768825614397565541555220632387914980206087568040119995156538118417339228798749823279481319704156173) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d673ff398c99adb3
  have hBridge46 : q11EdgeS002G003082P05AtanPositive.hi = N3.frac (483283881656991356193862753081179794670716642898177768870000638731818346575042398385428943457042291056801553560861661552182346324851881154951530088299904684543039374227482611) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6bbbcd70824cb389
  have hInt47 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (483283881656690313447935847026983355595784154430209154550925429722951743085768825614397565541555220632387914980206087568040119995156538118417339228798749823279481319704156173 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (483283881656690313447935847026983355595784154430209154550925429722951743085768825614397565541555220632387914980206087568040119995156538118417339228798749823279481319704156173 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G003082P05AtanShifted.hi) = q11EdgeS002G003082P05AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (483283881656991356193862753081179794670716642898177768870000638731818346575042398385428943457042291056801553560861661552182346324851881154951530088299904684543039374227482611 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (483283881656991356193862753081179794670716642898177768870000638731818346575042398385428943457042291056801553560861661552182346324851881154951530088299904684543039374227482611 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G003082P05AtanShifted.lo) = q11EdgeS002G003082P05AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G003082P05AtanValue_exact : atanI q11EdgeS002G003082P05AtanArgument = q11EdgeS002G003082P05AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G003082P05AtanArgument q11EdgeS002G003082P05AtanMagnitude q11EdgeS002G003082P05AtanPositive q11EdgeS002G003082P05AtanValue
    q11EdgeS002G003082P05AtanMagnitude_exact q11EdgeS002G003082P05AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G003082P05AtanArgument = N3.frac (954489699870067349237) (91788069112500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (91788069112500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 91788069112499999999 rfl
  have hInt7 : (0 : Int) * 91788069112500000000 ≤ (954489699870067349237 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 954489699870067349237 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G003082P05AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G003082P05AtanPositive.lo = N3.frac (483283881656690313447935847026983355595784154430209154550925429722951743085768825614397565541555220632387914980206087568040119995156538118417339228798749823279481319704156173) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d673ff398c99adb3
  have hBridge10 : q11EdgeS002G003082P05AtanPositive.hi = N3.frac (483283881656991356193862753081179794670716642898177768870000638731818346575042398385428943457042291056801553560861661552182346324851881154951530088299904684543039374227482611) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6bbbcd70824cb389
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1621698921954 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) ≤ (483283881656690313447935847026983355595784154430209154550925429722951743085768825614397565541555220632387914980206087568040119995156538118417339228798749823279481319704156173 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 303162881188849948127413847707621092559734552045497731323849644543149349002717695190632718107670935692813355260255784791567718443295694688464836393388374008901416527748661248 rfl
  have hInt13 : (483283881656690313447935847026983355595784154430209154550925429722951743085768825614397565541555220632387914980206087568040119995156538118417339228798749823279481319704156173 : Int) * 1099511627776 < ((1621698921954 : Int)+1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 24503518661553853060906440944821582577151316763413054103427821403273644017390227753182618134152070437990401820912978316454928936947433156173349218308163591098583472251338751 rfl
  have hBridge14 : (rdn q11EdgeS002G003082P05AtanPositive.lo) = N3.frac (1621698921954) 1099511627776 := root129_rdn_cert (1621698921954 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1621698921956 : Int)-1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) < (483283881656991356193862753081179794670716642898177768870000638731818346575042398385428943457042291056801553560861661552182346324851881154951530088299904684543039374227482611 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 306496480942695416504049561997010450145368249282111850202910997932273709238511042476223944094434855713574014690903904543477739329467396253001947641442001087319828135344603135 rfl
  have hInt17 : (483283881656991356193862753081179794670716642898177768870000638731818346575042398385428943457042291056801553560861661552182346324851881154951530088299904684543039374227482611 : Int) * 1099511627776 ≤ (1621698921956 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 21169918907708384684270726655432224991517619526798935224366468014149283781596880467591392147388150417229742390264858564544908050775731591636237970254536512680171864655396864 rfl
  have hBridge18 : (rup q11EdgeS002G003082P05AtanPositive.hi) = N3.frac (1621698921956) 1099511627776 := root129_rup_cert (1621698921956 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G003082P05AtanValue.lo = N3.frac (810849460977) (549755813888) := rfl
  have hBridge20 : q11EdgeS002G003082P05AtanValue.hi = N3.frac (405424730489) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1621698921954 : Int) * 549755813888 = (810849460977 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G003082P05AtanPositive.lo) = q11EdgeS002G003082P05AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1621698921956 : Int) * 274877906944 = (405424730489 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G003082P05AtanPositive.hi) = q11EdgeS002G003082P05AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G003082P05 : EV := ⟨⟨((-363085879839 : Rat) / 549755813888), ((-726171759675 : Rat) / 1099511627776)⟩, ⟨((233054332571 : Rat) / 549755813888), ((466108665143 : Rat) / 1099511627776)⟩, ⟨((810849460977 : Rat) / 549755813888), ((405424730489 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS002G003082P05AtU_exact : edge q11EdgeS002G003082P05U q11EdgeS002G003082Y = q11EdgeS002G003082P05 := by
  refine q11Edge082_exact q11EdgeS002G003082P05U q11EdgeS002G003082Y q11EdgeS002G003082P05LogArgument q11EdgeS002G003082P05AtanArgument q11EdgeS002G003082P05LogValue q11EdgeS002G003082P05AtanValue q11EdgeS002G003082P05
    q11EdgeS002G003082P05LogArgument_exact q11EdgeS002G003082P05AtanArgument_exact q11EdgeS002G003082P05LogValue_exact q11EdgeS002G003082P05AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G003082P05U = N3.frac (954489699870067349237) (627570522951553502500) := rfl
  have hBridge5 : q11EdgeS002G003082Y = N3.frac (36715227645000000) (251028209180621401) := rfl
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
  have hInt17 : 0 < (627570522951553502500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 627570522951553502499 rfl
  have hInt18 : (0 : Int) * 627570522951553502500 ≤ (954489699870067349237 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 954489699870067349237 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G003082P05U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (251028209180621401 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 251028209180621400 rfl
  have hInt22 : (0 : Int) * 251028209180621401 ≤ (36715227645000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 36715227645000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G003082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G003082P05LogValue.lo = N3.frac (233054332571) (274877906944) := rfl
  have hBridge25 : q11EdgeS002G003082P05LogValue.hi = N3.frac (466108665143) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (233054332571 : Int) * (549755813888 : Int) = (233054332571 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G003082P05LogValue.lo) = N3.frac (233054332571) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (466108665143 : Int) * (1099511627776 : Int) = (466108665143 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G003082P05LogValue.hi) = N3.frac (466108665143) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G003082P05AtanValue.lo = N3.frac (810849460977) (549755813888) := rfl
  have hBridge37 : q11EdgeS002G003082P05AtanValue.hi = N3.frac (405424730489) (274877906944) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((233054332571 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-316701481317 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G003082P05LogValue.lo) - (1 : Rat)) = N3.frac (-316701481317) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (627570522951553502500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (345010543617349079760864542720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (954489699870067349237 : Int) * (-316701481317 : Int) * (345010543617349079760864542720000 : Int) = (-302288301850669071931913469705129 : Int) * 627570522951553502500 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS002G003082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G003082P05LogValue.lo) - (1 : Rat))) = N3.frac (-302288301850669071931913469705129) (345010543617349079760864542720000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (251028209180621401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2156315897608431748505403392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (36715227645000000 : Int) * (810849460977 : Int) * (2156315897608431748505403392 : Int) = (465164414774939048580703125 : Int) * 251028209180621401 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS002G003082Y * q11EdgeS002G003082P05AtanValue.lo) = N3.frac (465164414774939048580703125) (2156315897608431748505403392) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (345010543617349079760864542720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2156315897608431748505403392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (345010543617349079760864542720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-302288301850669071931913469705129 : Int) * 2156315897608431748505403392 + (465164414774939048580703125 : Int) * 345010543617349079760864542720000) * (345010543617349079760864542720000 : Int) = (-227861995486678824159000969705129 : Int) * 345010543617349079760864542720000 * 2156315897608431748505403392 := rfl
  have hBridge57 : ((q11EdgeS002G003082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G003082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS002G003082Y * q11EdgeS002G003082P05AtanValue.lo)) = N3.frac (-227861995486678824159000969705129) (345010543617349079760864542720000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((466108665143 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-633402962633 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G003082P05LogValue.hi) - (1 : Rat)) = N3.frac (-633402962633) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (627570522951553502500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (690021087234698159521729085440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (954489699870067349237 : Int) * (-633402962633 : Int) * (690021087234698159521729085440000 : Int) = (-604576603700383654163956872061021 : Int) * 627570522951553502500 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS002G003082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G003082P05LogValue.hi) - (1 : Rat))) = N3.frac (-604576603700383654163956872061021) (690021087234698159521729085440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (251028209180621401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1078157948804215874252701696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (36715227645000000 : Int) * (405424730489 : Int) * (1078157948804215874252701696 : Int) = (232582207387756362006328125 : Int) * 251028209180621401 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS002G003082Y * q11EdgeS002G003082P05AtanValue.hi) = N3.frac (232582207387756362006328125) (1078157948804215874252701696) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (690021087234698159521729085440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1078157948804215874252701696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (690021087234698159521729085440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-604576603700383654163956872061021 : Int) * 1078157948804215874252701696 + (232582207387756362006328125 : Int) * 690021087234698159521729085440000) * (690021087234698159521729085440000 : Int) = (-455723990972219582479906872061021 : Int) * 690021087234698159521729085440000 * 1078157948804215874252701696 := rfl
  have hBridge77 : ((q11EdgeS002G003082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G003082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS002G003082Y * q11EdgeS002G003082P05AtanValue.hi)) = N3.frac (-455723990972219582479906872061021) (690021087234698159521729085440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (345010543617349079760864542720000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-726171759678 : Int) * 345010543617349079760864542720000 ≤ (-227861995486678824159000969705129 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 227953464368149983130354918096896 rfl
  have hInt80 : (-227861995486678824159000969705129 : Int) * 1099511627776 < ((-726171759678 : Int)+1) * 345010543617349079760864542720000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 117057079249199096630509624623103 rfl
  have hBridge81 : (rdn ((q11EdgeS002G003082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G003082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS002G003082Y * q11EdgeS002G003082P05AtanValue.lo))) = N3.frac (-726171759678) 1099511627776 := root129_rdn_cert (-726171759678 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (690021087234698159521729085440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-726171759675 : Int)-1) * 690021087234698159521729085440000 < (-455723990972219582479906872061021 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 327181376427068819413175006920703 rfl
  have hInt84 : (-455723990972219582479906872061021 : Int) * 1099511627776 ≤ (-726171759675 : Int) * 690021087234698159521729085440000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 362839710807629340108554078519296 rfl
  have hBridge85 : (rup ((q11EdgeS002G003082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G003082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS002G003082Y * q11EdgeS002G003082P05AtanValue.hi))) = N3.frac (-726171759675) 1099511627776 := root129_rup_cert (-726171759675 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G003082P05.g.lo = N3.frac (-363085879839) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-726171759678 : Int) * 549755813888 = (-363085879839 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G003082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G003082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS002G003082Y * q11EdgeS002G003082P05AtanValue.lo))) = q11EdgeS002G003082P05.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G003082P05.g.hi = N3.frac (-726171759675) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-726171759675 : Int) * 1099511627776 = (-726171759675 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G003082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G003082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS002G003082Y * q11EdgeS002G003082P05AtanValue.hi))) = q11EdgeS002G003082P05.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G003082P05.l.lo = N3.frac (233054332571) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (233054332571 : Int) * 549755813888 = (233054332571 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G003082P05LogValue.lo) = q11EdgeS002G003082P05.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G003082P05.l.hi = N3.frac (466108665143) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (466108665143 : Int) * 1099511627776 = (466108665143 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G003082P05LogValue.hi) = q11EdgeS002G003082P05.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G003082P05.a.lo = N3.frac (810849460977) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (810849460977 : Int) * 549755813888 = (810849460977 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS002G003082P05AtanValue.lo = q11EdgeS002G003082P05.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G003082P05.a.hi = N3.frac (405424730489) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (405424730489 : Int) * 274877906944 = (405424730489 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS002G003082P05AtanValue.hi = q11EdgeS002G003082P05.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G003082P05_exact : edge (q11EdgeS002G003082X - pinnedEdge 5) q11EdgeS002G003082Y = q11EdgeS002G003082P05 := by
  rw [q11EdgeS002G003082P05U_exact]
  exact q11EdgeS002G003082P05AtU_exact

end Li2Lean.P0.Q11Data
end
