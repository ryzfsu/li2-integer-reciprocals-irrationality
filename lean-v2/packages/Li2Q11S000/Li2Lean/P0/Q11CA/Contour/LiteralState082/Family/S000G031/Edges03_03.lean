/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S000G031.Coordinates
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
def q11EdgeS000G031082P03U : Rat := ((2226184159868973885231 : Rat) / 1250729927929600251250)
def q11EdgeS000G031082P03LogArgument : Rat := ((4960680682471049924502144374671459159923361 : Rat) / 1564325352618783038634344944624063126562500)
def q11EdgeS000G031082P03AtanArgument : Rat := ((2226184159868973885231 : Rat) / 69172023387500000000)
theorem q11EdgeS000G031082P03U_exact : q11EdgeS000G031082X - pinnedEdge 3 = q11EdgeS000G031082P03U := by
  have hBridge1 : q11EdgeS000G031082X = N3.frac (12031561459299896169049) (5002919711718401005000) := rfl
  have hBridge2 : pinnedEdge 3 = N3.frac (20) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5002919711718401005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1250729927929600251250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12031561459299896169049 : Int) * 32 - (20 : Int) * 5002919711718401005000) * (1250729927929600251250 : Int) = (2226184159868973885231 : Int) * 5002919711718401005000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G031082X - pinnedEdge 3) = N3.frac (2226184159868973885231) (1250729927929600251250) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G031082P03U = N3.frac (2226184159868973885231) (1250729927929600251250) := rfl
  have hInt9 : (1250729927929600251250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1250729927929600251250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2226184159868973885231 : Int) * 1250729927929600251250 = (2226184159868973885231 : Int) * 1250729927929600251250 := rfl
  have hBridge12 : (q11EdgeS000G031082X - pinnedEdge 3) = q11EdgeS000G031082P03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G031082P03LogArgument_exact : q11EdgeS000G031082P03U ^ 2 + q11EdgeS000G031082Y ^ 2 = q11EdgeS000G031082P03LogArgument := by
  have hBridge1 : q11EdgeS000G031082P03U = N3.frac (2226184159868973885231) (1250729927929600251250) := rfl
  have hInt2 : (1250729927929600251250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1250729927929600251250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1564325352618783038634344944624063126562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2226184159868973885231 : Int) * (2226184159868973885231 : Int) * (1564325352618783038634344944624063126562500 : Int) = (4955895913651529077526988124671459159923361 : Int) * 1250729927929600251250 * 1250729927929600251250 := rfl
  have hBridge6 : (q11EdgeS000G031082P03U * q11EdgeS000G031082P03U) = N3.frac (4955895913651529077526988124671459159923361) (1564325352618783038634344944624063126562500) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G031082P03U ^ 2) = (q11EdgeS000G031082P03U * q11EdgeS000G031082P03U) := pow_two q11EdgeS000G031082P03U
  have hBridge8 : (q11EdgeS000G031082P03U ^ 2) = N3.frac (4955895913651529077526988124671459159923361) (1564325352618783038634344944624063126562500) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G031082Y = N3.frac (55337618710000000) (1000583942343680201) := rfl
  have hInt10 : (1000583942343680201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1000583942343680201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1001168225676021144725980764559400401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (55337618710000000 : Int) * (55337618710000000 : Int) * (1001168225676021144725980764559400401 : Int) = (3062252044493342064100000000000000 : Int) * 1000583942343680201 * 1000583942343680201 := rfl
  have hBridge14 : (q11EdgeS000G031082Y * q11EdgeS000G031082Y) = N3.frac (3062252044493342064100000000000000) (1001168225676021144725980764559400401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G031082Y ^ 2) = (q11EdgeS000G031082Y * q11EdgeS000G031082Y) := pow_two q11EdgeS000G031082Y
  have hBridge16 : (q11EdgeS000G031082Y ^ 2) = N3.frac (3062252044493342064100000000000000) (1001168225676021144725980764559400401) := hBridge15.trans hBridge14
  have hInt17 : (1564325352618783038634344944624063126562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1001168225676021144725980764559400401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1564325352618783038634344944624063126562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((4955895913651529077526988124671459159923361 : Int) * 1001168225676021144725980764559400401 + (3062252044493342064100000000000000 : Int) * 1564325352618783038634344944624063126562500) * (1564325352618783038634344944624063126562500 : Int) = (4960680682471049924502144374671459159923361 : Int) * 1564325352618783038634344944624063126562500 * 1001168225676021144725980764559400401 := rfl
  have hBridge21 : ((q11EdgeS000G031082P03U ^ 2) + (q11EdgeS000G031082Y ^ 2)) = N3.frac (4960680682471049924502144374671459159923361) (1564325352618783038634344944624063126562500) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G031082P03LogArgument = N3.frac (4960680682471049924502144374671459159923361) (1564325352618783038634344944624063126562500) := rfl
  have hInt23 : (1564325352618783038634344944624063126562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1564325352618783038634344944624063126562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4960680682471049924502144374671459159923361 : Int) * 1564325352618783038634344944624063126562500 = (4960680682471049924502144374671459159923361 : Int) * 1564325352618783038634344944624063126562500 := rfl
  have hBridge26 : ((q11EdgeS000G031082P03U ^ 2) + (q11EdgeS000G031082Y ^ 2)) = q11EdgeS000G031082P03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G031082P03AtanArgument_exact : q11EdgeS000G031082P03U / q11EdgeS000G031082Y = q11EdgeS000G031082P03AtanArgument := by
  have hBridge1 : q11EdgeS000G031082P03U = N3.frac (2226184159868973885231) (1250729927929600251250) := rfl
  have hBridge2 : q11EdgeS000G031082Y = N3.frac (55337618710000000) (1000583942343680201) := rfl
  have hInt3 : (1250729927929600251250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1000583942343680201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (69172023387500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (55337618710000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2226184159868973885231 : Int) * 1000583942343680201 * (69172023387500000000 : Int) = (2226184159868973885231 : Int) * 1250729927929600251250 * (55337618710000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G031082P03U / q11EdgeS000G031082Y) = N3.frac (2226184159868973885231) (69172023387500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G031082P03AtanArgument = N3.frac (2226184159868973885231) (69172023387500000000) := rfl
  have hInt10 : (69172023387500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (69172023387500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2226184159868973885231 : Int) * 69172023387500000000 = (2226184159868973885231 : Int) * 69172023387500000000 := rfl
  have hBridge13 : (q11EdgeS000G031082P03U / q11EdgeS000G031082Y) = q11EdgeS000G031082P03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G031082P03LogK : Int := 2
def q11EdgeS000G031082P03LogDown : Rat := ((871673862941 : Rat) / 1099511627776)
def q11EdgeS000G031082P03LogUp : Rat := ((435836931471 : Rat) / 549755813888)
def q11EdgeS000G031082P03LogY : Rat := ((-227837764835 : Rat) / 1971185490717)
theorem q11EdgeS000G031082P03LogK_exact : logRed q11EdgeS000G031082P03LogArgument = q11EdgeS000G031082P03LogK := by
  have hBridge1 : q11EdgeS000G031082P03LogArgument = N3.frac (4960680682471049924502144374671459159923361) (1564325352618783038634344944624063126562500) := rfl
  have hInt2 : (1564325352618783038634344944624063126562500 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (401471592754054674293597778398119731895241 : Int) * 4960680682471049924502144374671459159923361 + (-1273119029492107152006490860530550957224698 : Int) * 1564325352618783038634344944624063126562500 = 1 := rfl
  have hBridge4 : q11EdgeS000G031082P03LogArgument.num = (4960680682471049924502144374671459159923361 : Int) ∧ q11EdgeS000G031082P03LogArgument.den = (1564325352618783038634344944624063126562500 : Nat) := N3.canonical hInt2 (401471592754054674293597778398119731895241) (-1273119029492107152006490860530550957224698) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 141 ≤ 4960680682471049924502144374671459159923361 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (4960680682471049924502144374671459159923361 : Nat) < 2 ^ (141 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 4960680682471049924502144374671459159923361 = 141 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1564325352618783038634344944624063126562500 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1564325352618783038634344944624063126562500 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1564325352618783038634344944624063126562500 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (1564325352618783038634344944624063126562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3128650705237566077268689889248126253125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4960680682471049924502144374671459159923361 : Int) * 1 * (3128650705237566077268689889248126253125000 : Int) = (4960680682471049924502144374671459159923361 : Int) * 1564325352618783038634344944624063126562500 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS000G031082P03LogArgument / pow2z (1 : Int)) = N3.frac (4960680682471049924502144374671459159923361) (3128650705237566077268689889248126253125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (3128650705237566077268689889248126253125000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3128650705237566077268689889248126253124999 rfl
  have hInt41 : (4 : Int) * 3128650705237566077268689889248126253125000 < (4960680682471049924502144374671459159923361 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2367439226462885464431673567021872467270082 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS000G031082P03LogArgument / pow2z (1 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (141 : Int) - 140 = 1 := rfl
  have he : (Nat.log2 q11EdgeS000G031082P03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G031082P03LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 4960680682471049924502144374671459159923361 : Int) - (Nat.log2 1564325352618783038634344944624063126562500 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS000G031082P03LogArgument (1) he hBridge42
theorem q11EdgeS000G031082P03LogDown_exact : rdn (q11EdgeS000G031082P03LogArgument / pow2z q11EdgeS000G031082P03LogK) = q11EdgeS000G031082P03LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G031082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G031082P03LogK]
  have hBridge8 : pow2z q11EdgeS000G031082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G031082P03LogArgument = N3.frac (4960680682471049924502144374671459159923361) (1564325352618783038634344944624063126562500) := rfl
  have hInt10 : (1564325352618783038634344944624063126562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6257301410475132154537379778496252506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4960680682471049924502144374671459159923361 : Int) * 1 * (6257301410475132154537379778496252506250000 : Int) = (4960680682471049924502144374671459159923361 : Int) * 1564325352618783038634344944624063126562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G031082P03LogArgument / pow2z q11EdgeS000G031082P03LogK) = N3.frac (4960680682471049924502144374671459159923361) (6257301410475132154537379778496252506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6257301410475132154537379778496252506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (871673862941 : Int) * 6257301410475132154537379778496252506250000 ≤ (4960680682471049924502144374671459159923361 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5676365122036655495370339921349910637625136 rfl
  have hInt18 : (4960680682471049924502144374671459159923361 : Int) * 1099511627776 < ((871673862941 : Int)+1) * 6257301410475132154537379778496252506250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 580936288438476659167039857146341868624863 rfl
  have hBridge19 : (rdn (q11EdgeS000G031082P03LogArgument / pow2z q11EdgeS000G031082P03LogK)) = N3.frac (871673862941) 1099511627776 := root129_rdn_cert (871673862941 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G031082P03LogDown = N3.frac (871673862941) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (871673862941 : Int) * 1099511627776 = (871673862941 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G031082P03LogArgument / pow2z q11EdgeS000G031082P03LogK)) = q11EdgeS000G031082P03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G031082P03LogUp_exact : rup (q11EdgeS000G031082P03LogArgument / pow2z q11EdgeS000G031082P03LogK) = q11EdgeS000G031082P03LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G031082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G031082P03LogK]
  have hBridge8 : pow2z q11EdgeS000G031082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G031082P03LogArgument = N3.frac (4960680682471049924502144374671459159923361) (1564325352618783038634344944624063126562500) := rfl
  have hInt10 : (1564325352618783038634344944624063126562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6257301410475132154537379778496252506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4960680682471049924502144374671459159923361 : Int) * 1 * (6257301410475132154537379778496252506250000 : Int) = (4960680682471049924502144374671459159923361 : Int) * 1564325352618783038634344944624063126562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G031082P03LogArgument / pow2z q11EdgeS000G031082P03LogK) = N3.frac (4960680682471049924502144374671459159923361) (6257301410475132154537379778496252506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6257301410475132154537379778496252506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((871673862942 : Int)-1) * 6257301410475132154537379778496252506250000 < (4960680682471049924502144374671459159923361 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5676365122036655495370339921349910637625135 rfl
  have hInt18 : (4960680682471049924502144374671459159923361 : Int) * 1099511627776 ≤ (871673862942 : Int) * 6257301410475132154537379778496252506250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 580936288438476659167039857146341868624864 rfl
  have hBridge19 : (rup (q11EdgeS000G031082P03LogArgument / pow2z q11EdgeS000G031082P03LogK)) = N3.frac (871673862942) 1099511627776 := root129_rup_cert (871673862942 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G031082P03LogUp = N3.frac (435836931471) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (871673862942 : Int) * 549755813888 = (435836931471 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G031082P03LogArgument / pow2z q11EdgeS000G031082P03LogK)) = q11EdgeS000G031082P03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G031082P03LogY_exact : logCoordinate q11EdgeS000G031082P03LogDown = q11EdgeS000G031082P03LogY := by
  have hBridge1 : q11EdgeS000G031082P03LogDown = N3.frac (871673862941) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((871673862941 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-227837764835 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS000G031082P03LogDown - (1 : Rat)) = N3.frac (-227837764835) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((871673862941 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1971185490717 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS000G031082P03LogDown + (1 : Rat)) = N3.frac (1971185490717) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1971185490717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1971185490717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-227837764835 : Int) * 1099511627776 * (1971185490717 : Int) = (-227837764835 : Int) * 1099511627776 * (1971185490717 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G031082P03LogDown - (1 : Rat)) / (q11EdgeS000G031082P03LogDown + (1 : Rat))) = N3.frac (-227837764835) (1971185490717) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G031082P03LogDown = ((q11EdgeS000G031082P03LogDown - (1 : Rat)) / (q11EdgeS000G031082P03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G031082P03LogDown = N3.frac (-227837764835) (1971185490717) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G031082P03LogY = N3.frac (-227837764835) (1971185490717) := rfl
  have hInt23 : (1971185490717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1971185490717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-227837764835 : Int) * 1971185490717 = (-227837764835 : Int) * 1971185490717 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G031082P03LogDown = q11EdgeS000G031082P03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G031082P03LogH0 : Rat := ((22834405586301113835711646037678122099998229715712222477887538598430505463382224815297865159961667484581382324609573088076116 : Rat) / 22732353888209156325424663526874351894919192648725245123455176215900075770716679343259229395478151570510017447537494527389191)
def q11EdgeS000G031082P03LogH1 : Rat := ((1965933452628851215831730729699230138849192528754236650297969586184503292052558712015294393544721893 : Rat) / 5850452003216997249468715548737306734283326123697125142144435056678627436605965145247172018705933519)
def q11EdgeS000G031082P03LogH2 : Rat := ((1520205218077146008465035826106482171127607275633889103641665273413541150496 : Rat) / 7528430361912297409968940248752359706202613311257921924653421749122596594355)
def q11EdgeS000G031082P03LogH3 : Rat := ((55939636004990441608441148497795957232107431571277 : Rat) / 387506904991256806640586084938027241860652098484639)
def q11EdgeS000G031082P03LogH4 : Rat := ((1600314261137425921781852 : Rat) / 14247098208981807008304993)
def q11EdgeS000G031082P03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G031082P03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G031082P03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G031082P03LogP1 : Rat := ((51910047085008762577225 : Rat) / 3885572238813220093174089)
def q11EdgeS000G031082P03LogP2 : Rat := ((2694652988367826728817671474061009624088700625 : Rat) / 15097671623035979479503353958624437994570860979921)
def q11EdgeS000G031082P03LogP3 : Rat := ((139879563503933454896952002706985049728318738841411473584476468265625 : Rat) / 58663093729186733064693040899369036671708675152659131880416273369786466969)
def q11EdgeS000G031082P03LogP4 : Rat := ((7261154727719658931884904791994436986128930556690652799847919667808387059567497800875390625 : Rat) / 227939688437025866862417488911843119517532186637550330213419547662803666361271369295344364365166241)
def q11EdgeS000G031082P03LogP5 : Rat := ((376926883807461476263330532912714657501069900894368399627302254880825260884398277917187632436097766407953603515625 : Rat) / 885676125514642454237324552995104619282565947352931628186565307112989965092857636750359586836811100149740939514447838729449)
def q11EdgeS000G031082P03LogP6 : Rat := ((19566292286050952158080639305634130004280535059673689786516066502059644253393333213094356042245414676684239098547314987508147695556640625 : Rat) / 3441358565879347803993817427024882165863481723582783363445123227597422312157766954114359498157201581307177486269413970438063124111204227415328046961)
theorem q11EdgeS000G031082P03LogH6_exact : hsum (q11EdgeS000G031082P03LogY ^ 2) 6 0 = q11EdgeS000G031082P03LogH6 := by
  have hBridge1 : q11EdgeS000G031082P03LogY = N3.frac (-227837764835) (1971185490717) := rfl
  have hInt2 : (1971185490717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1971185490717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3885572238813220093174089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-227837764835 : Int) * (-227837764835 : Int) * (3885572238813220093174089 : Int) = (51910047085008762577225 : Int) * 1971185490717 * 1971185490717 := rfl
  have hBridge6 : (q11EdgeS000G031082P03LogY * q11EdgeS000G031082P03LogY) = N3.frac (51910047085008762577225) (3885572238813220093174089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G031082P03LogY ^ 2) = (q11EdgeS000G031082P03LogY * q11EdgeS000G031082P03LogY) := pow_two q11EdgeS000G031082P03LogY
  have hBridge8 : (q11EdgeS000G031082P03LogY ^ 2) = N3.frac (51910047085008762577225) (3885572238813220093174089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G031082P03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G031082P03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G031082P03LogH5_exact : hsum (q11EdgeS000G031082P03LogY ^ 2) 5 1 = q11EdgeS000G031082P03LogH5 := by
  have hBridge1 : q11EdgeS000G031082P03LogY = N3.frac (-227837764835) (1971185490717) := rfl
  have hInt2 : (1971185490717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1971185490717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3885572238813220093174089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-227837764835 : Int) * (-227837764835 : Int) * (3885572238813220093174089 : Int) = (51910047085008762577225 : Int) * 1971185490717 * 1971185490717 := rfl
  have hBridge6 : (q11EdgeS000G031082P03LogY * q11EdgeS000G031082P03LogY) = N3.frac (51910047085008762577225) (3885572238813220093174089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G031082P03LogY ^ 2) = (q11EdgeS000G031082P03LogY * q11EdgeS000G031082P03LogY) := pow_two q11EdgeS000G031082P03LogY
  have hBridge8 : (q11EdgeS000G031082P03LogY ^ 2) = N3.frac (51910047085008762577225) (3885572238813220093174089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G031082P03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G031082P03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3885572238813220093174089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (51910047085008762577225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3885572238813220093174089 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G031082P03LogY ^ 2) * q11EdgeS000G031082P03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G031082P03LogY ^ 2) * q11EdgeS000G031082P03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G031082P03LogY ^ 2) * q11EdgeS000G031082P03LogH6)) = q11EdgeS000G031082P03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G031082P03LogY ^ 2) 5 0 q11EdgeS000G031082P03LogH6 q11EdgeS000G031082P03LogH5 q11EdgeS000G031082P03LogH6_exact hBridge32
theorem q11EdgeS000G031082P03LogH4_exact : hsum (q11EdgeS000G031082P03LogY ^ 2) 4 2 = q11EdgeS000G031082P03LogH4 := by
  have hBridge1 : q11EdgeS000G031082P03LogY = N3.frac (-227837764835) (1971185490717) := rfl
  have hInt2 : (1971185490717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1971185490717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3885572238813220093174089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-227837764835 : Int) * (-227837764835 : Int) * (3885572238813220093174089 : Int) = (51910047085008762577225 : Int) * 1971185490717 * 1971185490717 := rfl
  have hBridge6 : (q11EdgeS000G031082P03LogY * q11EdgeS000G031082P03LogY) = N3.frac (51910047085008762577225) (3885572238813220093174089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G031082P03LogY ^ 2) = (q11EdgeS000G031082P03LogY * q11EdgeS000G031082P03LogY) := pow_two q11EdgeS000G031082P03LogY
  have hBridge8 : (q11EdgeS000G031082P03LogY ^ 2) = N3.frac (51910047085008762577225) (3885572238813220093174089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G031082P03LogH4 = N3.frac (1600314261137425921781852) (14247098208981807008304993) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G031082P03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3885572238813220093174089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (42741294626945421024914979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (51910047085008762577225 : Int) * (1 : Int) * (42741294626945421024914979 : Int) = (51910047085008762577225 : Int) * 3885572238813220093174089 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G031082P03LogY ^ 2) * q11EdgeS000G031082P03LogH5) = N3.frac (51910047085008762577225) (42741294626945421024914979) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (42741294626945421024914979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (14247098208981807008304993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 42741294626945421024914979 + (51910047085008762577225 : Int) * 9) * (14247098208981807008304993 : Int) = (1600314261137425921781852 : Int) * 9 * 42741294626945421024914979 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G031082P03LogY ^ 2) * q11EdgeS000G031082P03LogH5)) = N3.frac (1600314261137425921781852) (14247098208981807008304993) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (14247098208981807008304993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (14247098208981807008304993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1600314261137425921781852 : Int) * 14247098208981807008304993 = (1600314261137425921781852 : Int) * 14247098208981807008304993 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G031082P03LogY ^ 2) * q11EdgeS000G031082P03LogH5)) = q11EdgeS000G031082P03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G031082P03LogY ^ 2) 4 1 q11EdgeS000G031082P03LogH5 q11EdgeS000G031082P03LogH4 q11EdgeS000G031082P03LogH5_exact hBridge32
theorem q11EdgeS000G031082P03LogH3_exact : hsum (q11EdgeS000G031082P03LogY ^ 2) 3 3 = q11EdgeS000G031082P03LogH3 := by
  have hBridge1 : q11EdgeS000G031082P03LogY = N3.frac (-227837764835) (1971185490717) := rfl
  have hInt2 : (1971185490717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1971185490717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3885572238813220093174089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-227837764835 : Int) * (-227837764835 : Int) * (3885572238813220093174089 : Int) = (51910047085008762577225 : Int) * 1971185490717 * 1971185490717 := rfl
  have hBridge6 : (q11EdgeS000G031082P03LogY * q11EdgeS000G031082P03LogY) = N3.frac (51910047085008762577225) (3885572238813220093174089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G031082P03LogY ^ 2) = (q11EdgeS000G031082P03LogY * q11EdgeS000G031082P03LogY) := pow_two q11EdgeS000G031082P03LogY
  have hBridge8 : (q11EdgeS000G031082P03LogY ^ 2) = N3.frac (51910047085008762577225) (3885572238813220093174089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G031082P03LogH3 = N3.frac (55939636004990441608441148497795957232107431571277) (387506904991256806640586084938027241860652098484639) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G031082P03LogH4 = N3.frac (1600314261137425921781852) (14247098208981807008304993) := rfl
  have hInt19 : (3885572238813220093174089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (14247098208981807008304993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (55358129284465258091512297848289605980093156926377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (51910047085008762577225 : Int) * (1600314261137425921781852 : Int) * (55358129284465258091512297848289605980093156926377 : Int) = (83072388646454788132692949929478750287753520700 : Int) * 3885572238813220093174089 * 14247098208981807008304993 := rfl
  have hBridge23 : ((q11EdgeS000G031082P03LogY ^ 2) * q11EdgeS000G031082P03LogH4) = N3.frac (83072388646454788132692949929478750287753520700) (55358129284465258091512297848289605980093156926377) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (55358129284465258091512297848289605980093156926377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (387506904991256806640586084938027241860652098484639 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 55358129284465258091512297848289605980093156926377 + (83072388646454788132692949929478750287753520700 : Int) * 7) * (387506904991256806640586084938027241860652098484639 : Int) = (55939636004990441608441148497795957232107431571277 : Int) * 7 * 55358129284465258091512297848289605980093156926377 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G031082P03LogY ^ 2) * q11EdgeS000G031082P03LogH4)) = N3.frac (55939636004990441608441148497795957232107431571277) (387506904991256806640586084938027241860652098484639) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (387506904991256806640586084938027241860652098484639 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (387506904991256806640586084938027241860652098484639 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (55939636004990441608441148497795957232107431571277 : Int) * 387506904991256806640586084938027241860652098484639 = (55939636004990441608441148497795957232107431571277 : Int) * 387506904991256806640586084938027241860652098484639 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G031082P03LogY ^ 2) * q11EdgeS000G031082P03LogH4)) = q11EdgeS000G031082P03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G031082P03LogY ^ 2) 3 2 q11EdgeS000G031082P03LogH4 q11EdgeS000G031082P03LogH3 q11EdgeS000G031082P03LogH4_exact hBridge32
theorem q11EdgeS000G031082P03LogH2_exact : hsum (q11EdgeS000G031082P03LogY ^ 2) 2 4 = q11EdgeS000G031082P03LogH2 := by
  have hBridge1 : q11EdgeS000G031082P03LogY = N3.frac (-227837764835) (1971185490717) := rfl
  have hInt2 : (1971185490717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1971185490717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3885572238813220093174089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-227837764835 : Int) * (-227837764835 : Int) * (3885572238813220093174089 : Int) = (51910047085008762577225 : Int) * 1971185490717 * 1971185490717 := rfl
  have hBridge6 : (q11EdgeS000G031082P03LogY * q11EdgeS000G031082P03LogY) = N3.frac (51910047085008762577225) (3885572238813220093174089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G031082P03LogY ^ 2) = (q11EdgeS000G031082P03LogY * q11EdgeS000G031082P03LogY) := pow_two q11EdgeS000G031082P03LogY
  have hBridge8 : (q11EdgeS000G031082P03LogY ^ 2) = N3.frac (51910047085008762577225) (3885572238813220093174089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G031082P03LogH2 = N3.frac (1520205218077146008465035826106482171127607275633889103641665273413541150496) (7528430361912297409968940248752359706202613311257921924653421749122596594355) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G031082P03LogH3 = N3.frac (55939636004990441608441148497795957232107431571277) (387506904991256806640586084938027241860652098484639) := rfl
  have hInt19 : (3885572238813220093174089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (387506904991256806640586084938027241860652098484639 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1505686072382459481993788049750471941240522662251584384930684349824519318871 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (51910047085008762577225 : Int) * (55939636004990441608441148497795957232107431571277 : Int) * (1505686072382459481993788049750471941240522662251584384930684349824519318871 : Int) = (2903829138937305294249555271202045977416922676460943742196184717804366325 : Int) * 3885572238813220093174089 * 387506904991256806640586084938027241860652098484639 := rfl
  have hBridge23 : ((q11EdgeS000G031082P03LogY ^ 2) * q11EdgeS000G031082P03LogH3) = N3.frac (2903829138937305294249555271202045977416922676460943742196184717804366325) (1505686072382459481993788049750471941240522662251584384930684349824519318871) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1505686072382459481993788049750471941240522662251584384930684349824519318871 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (7528430361912297409968940248752359706202613311257921924653421749122596594355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1505686072382459481993788049750471941240522662251584384930684349824519318871 + (2903829138937305294249555271202045977416922676460943742196184717804366325 : Int) * 5) * (7528430361912297409968940248752359706202613311257921924653421749122596594355 : Int) = (1520205218077146008465035826106482171127607275633889103641665273413541150496 : Int) * 5 * 1505686072382459481993788049750471941240522662251584384930684349824519318871 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G031082P03LogY ^ 2) * q11EdgeS000G031082P03LogH3)) = N3.frac (1520205218077146008465035826106482171127607275633889103641665273413541150496) (7528430361912297409968940248752359706202613311257921924653421749122596594355) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7528430361912297409968940248752359706202613311257921924653421749122596594355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7528430361912297409968940248752359706202613311257921924653421749122596594355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1520205218077146008465035826106482171127607275633889103641665273413541150496 : Int) * 7528430361912297409968940248752359706202613311257921924653421749122596594355 = (1520205218077146008465035826106482171127607275633889103641665273413541150496 : Int) * 7528430361912297409968940248752359706202613311257921924653421749122596594355 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G031082P03LogY ^ 2) * q11EdgeS000G031082P03LogH3)) = q11EdgeS000G031082P03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G031082P03LogY ^ 2) 2 3 q11EdgeS000G031082P03LogH3 q11EdgeS000G031082P03LogH2 q11EdgeS000G031082P03LogH3_exact hBridge32
theorem q11EdgeS000G031082P03LogH1_exact : hsum (q11EdgeS000G031082P03LogY ^ 2) 1 5 = q11EdgeS000G031082P03LogH1 := by
  have hBridge1 : q11EdgeS000G031082P03LogY = N3.frac (-227837764835) (1971185490717) := rfl
  have hInt2 : (1971185490717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1971185490717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3885572238813220093174089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-227837764835 : Int) * (-227837764835 : Int) * (3885572238813220093174089 : Int) = (51910047085008762577225 : Int) * 1971185490717 * 1971185490717 := rfl
  have hBridge6 : (q11EdgeS000G031082P03LogY * q11EdgeS000G031082P03LogY) = N3.frac (51910047085008762577225) (3885572238813220093174089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G031082P03LogY ^ 2) = (q11EdgeS000G031082P03LogY * q11EdgeS000G031082P03LogY) := pow_two q11EdgeS000G031082P03LogY
  have hBridge8 : (q11EdgeS000G031082P03LogY ^ 2) = N3.frac (51910047085008762577225) (3885572238813220093174089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G031082P03LogH1 = N3.frac (1965933452628851215831730729699230138849192528754236650297969586184503292052558712015294393544721893) (5850452003216997249468715548737306734283326123697125142144435056678627436605965145247172018705933519) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G031082P03LogH2 = N3.frac (1520205218077146008465035826106482171127607275633889103641665273413541150496) (7528430361912297409968940248752359706202613311257921924653421749122596594355) := rfl
  have hInt19 : (3885572238813220093174089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (7528430361912297409968940248752359706202613311257921924653421749122596594355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5850452003216997249468715548737306734283326123697125142144435056678627436605965145247172018705933519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (51910047085008762577225 : Int) * (1520205218077146008465035826106482171127607275633889103641665273413541150496 : Int) * (5850452003216997249468715548737306734283326123697125142144435056678627436605965145247172018705933519 : Int) = (15782784889852132675492213453461227421417154188528269583157900624960813183903663599570387309410720 : Int) * 3885572238813220093174089 * 7528430361912297409968940248752359706202613311257921924653421749122596594355 := rfl
  have hBridge23 : ((q11EdgeS000G031082P03LogY ^ 2) * q11EdgeS000G031082P03LogH2) = N3.frac (15782784889852132675492213453461227421417154188528269583157900624960813183903663599570387309410720) (5850452003216997249468715548737306734283326123697125142144435056678627436605965145247172018705933519) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5850452003216997249468715548737306734283326123697125142144435056678627436605965145247172018705933519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5850452003216997249468715548737306734283326123697125142144435056678627436605965145247172018705933519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 5850452003216997249468715548737306734283326123697125142144435056678627436605965145247172018705933519 + (15782784889852132675492213453461227421417154188528269583157900624960813183903663599570387309410720 : Int) * 3) * (5850452003216997249468715548737306734283326123697125142144435056678627436605965145247172018705933519 : Int) = (1965933452628851215831730729699230138849192528754236650297969586184503292052558712015294393544721893 : Int) * 3 * 5850452003216997249468715548737306734283326123697125142144435056678627436605965145247172018705933519 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G031082P03LogY ^ 2) * q11EdgeS000G031082P03LogH2)) = N3.frac (1965933452628851215831730729699230138849192528754236650297969586184503292052558712015294393544721893) (5850452003216997249468715548737306734283326123697125142144435056678627436605965145247172018705933519) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5850452003216997249468715548737306734283326123697125142144435056678627436605965145247172018705933519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5850452003216997249468715548737306734283326123697125142144435056678627436605965145247172018705933519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1965933452628851215831730729699230138849192528754236650297969586184503292052558712015294393544721893 : Int) * 5850452003216997249468715548737306734283326123697125142144435056678627436605965145247172018705933519 = (1965933452628851215831730729699230138849192528754236650297969586184503292052558712015294393544721893 : Int) * 5850452003216997249468715548737306734283326123697125142144435056678627436605965145247172018705933519 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G031082P03LogY ^ 2) * q11EdgeS000G031082P03LogH2)) = q11EdgeS000G031082P03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G031082P03LogY ^ 2) 1 4 q11EdgeS000G031082P03LogH2 q11EdgeS000G031082P03LogH1 q11EdgeS000G031082P03LogH2_exact hBridge32
theorem q11EdgeS000G031082P03LogH0_exact : hsum (q11EdgeS000G031082P03LogY ^ 2) 0 6 = q11EdgeS000G031082P03LogH0 := by
  have hBridge1 : q11EdgeS000G031082P03LogY = N3.frac (-227837764835) (1971185490717) := rfl
  have hInt2 : (1971185490717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1971185490717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3885572238813220093174089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-227837764835 : Int) * (-227837764835 : Int) * (3885572238813220093174089 : Int) = (51910047085008762577225 : Int) * 1971185490717 * 1971185490717 := rfl
  have hBridge6 : (q11EdgeS000G031082P03LogY * q11EdgeS000G031082P03LogY) = N3.frac (51910047085008762577225) (3885572238813220093174089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G031082P03LogY ^ 2) = (q11EdgeS000G031082P03LogY * q11EdgeS000G031082P03LogY) := pow_two q11EdgeS000G031082P03LogY
  have hBridge8 : (q11EdgeS000G031082P03LogY ^ 2) = N3.frac (51910047085008762577225) (3885572238813220093174089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G031082P03LogH0 = N3.frac (22834405586301113835711646037678122099998229715712222477887538598430505463382224815297865159961667484581382324609573088076116) (22732353888209156325424663526874351894919192648725245123455176215900075770716679343259229395478151570510017447537494527389191) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G031082P03LogH1 = N3.frac (1965933452628851215831730729699230138849192528754236650297969586184503292052558712015294393544721893) (5850452003216997249468715548737306734283326123697125142144435056678627436605965145247172018705933519) := rfl
  have hInt19 : (3885572238813220093174089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5850452003216997249468715548737306734283326123697125142144435056678627436605965145247172018705933519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (22732353888209156325424663526874351894919192648725245123455176215900075770716679343259229395478151570510017447537494527389191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (51910047085008762577225 : Int) * (1965933452628851215831730729699230138849192528754236650297969586184503292052558712015294393544721893 : Int) * (22732353888209156325424663526874351894919192648725245123455176215900075770716679343259229395478151570510017447537494527389191 : Int) = (102051698091957510286982510803770205079037066986977354432362382530429692665545472038635764483515914071364877072078560686925 : Int) * 3885572238813220093174089 * 5850452003216997249468715548737306734283326123697125142144435056678627436605965145247172018705933519 := rfl
  have hBridge23 : ((q11EdgeS000G031082P03LogY ^ 2) * q11EdgeS000G031082P03LogH1) = N3.frac (102051698091957510286982510803770205079037066986977354432362382530429692665545472038635764483515914071364877072078560686925) (22732353888209156325424663526874351894919192648725245123455176215900075770716679343259229395478151570510017447537494527389191) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (22732353888209156325424663526874351894919192648725245123455176215900075770716679343259229395478151570510017447537494527389191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (22732353888209156325424663526874351894919192648725245123455176215900075770716679343259229395478151570510017447537494527389191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 22732353888209156325424663526874351894919192648725245123455176215900075770716679343259229395478151570510017447537494527389191 + (102051698091957510286982510803770205079037066986977354432362382530429692665545472038635764483515914071364877072078560686925 : Int) * 1) * (22732353888209156325424663526874351894919192648725245123455176215900075770716679343259229395478151570510017447537494527389191 : Int) = (22834405586301113835711646037678122099998229715712222477887538598430505463382224815297865159961667484581382324609573088076116 : Int) * 1 * 22732353888209156325424663526874351894919192648725245123455176215900075770716679343259229395478151570510017447537494527389191 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G031082P03LogY ^ 2) * q11EdgeS000G031082P03LogH1)) = N3.frac (22834405586301113835711646037678122099998229715712222477887538598430505463382224815297865159961667484581382324609573088076116) (22732353888209156325424663526874351894919192648725245123455176215900075770716679343259229395478151570510017447537494527389191) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (22732353888209156325424663526874351894919192648725245123455176215900075770716679343259229395478151570510017447537494527389191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (22732353888209156325424663526874351894919192648725245123455176215900075770716679343259229395478151570510017447537494527389191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (22834405586301113835711646037678122099998229715712222477887538598430505463382224815297865159961667484581382324609573088076116 : Int) * 22732353888209156325424663526874351894919192648725245123455176215900075770716679343259229395478151570510017447537494527389191 = (22834405586301113835711646037678122099998229715712222477887538598430505463382224815297865159961667484581382324609573088076116 : Int) * 22732353888209156325424663526874351894919192648725245123455176215900075770716679343259229395478151570510017447537494527389191 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G031082P03LogY ^ 2) * q11EdgeS000G031082P03LogH1)) = q11EdgeS000G031082P03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G031082P03LogY ^ 2) 0 5 q11EdgeS000G031082P03LogH1 q11EdgeS000G031082P03LogH0 q11EdgeS000G031082P03LogH1_exact hBridge32
theorem q11EdgeS000G031082P03LogP0_exact : (q11EdgeS000G031082P03LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G031082P03LogP0 := by
  have hBridge1 : q11EdgeS000G031082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G031082P03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G031082P03LogP1_exact : (q11EdgeS000G031082P03LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G031082P03LogP1 := by
  have hBridge1 : q11EdgeS000G031082P03LogP1 = N3.frac (51910047085008762577225) (3885572238813220093174089) := rfl
  have hBridge2 : q11EdgeS000G031082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G031082P03LogY = N3.frac (-227837764835) (1971185490717) := rfl
  have hInt4 : (1971185490717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1971185490717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3885572238813220093174089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-227837764835 : Int) * (-227837764835 : Int) * (3885572238813220093174089 : Int) = (51910047085008762577225 : Int) * 1971185490717 * 1971185490717 := rfl
  have hBridge8 : (q11EdgeS000G031082P03LogY * q11EdgeS000G031082P03LogY) = N3.frac (51910047085008762577225) (3885572238813220093174089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G031082P03LogY ^ 2) = (q11EdgeS000G031082P03LogY * q11EdgeS000G031082P03LogY) := pow_two q11EdgeS000G031082P03LogY
  have hBridge10 : (q11EdgeS000G031082P03LogY ^ 2) = N3.frac (51910047085008762577225) (3885572238813220093174089) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3885572238813220093174089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3885572238813220093174089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (51910047085008762577225 : Int) * (3885572238813220093174089 : Int) = (51910047085008762577225 : Int) * 1 * 3885572238813220093174089 := rfl
  have hBridge15 : (q11EdgeS000G031082P03LogP0 * (q11EdgeS000G031082P03LogY ^ 2)) = N3.frac (51910047085008762577225) (3885572238813220093174089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3885572238813220093174089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3885572238813220093174089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (51910047085008762577225 : Int) * 3885572238813220093174089 = (51910047085008762577225 : Int) * 3885572238813220093174089 := rfl
  have hBridge19 : (q11EdgeS000G031082P03LogP0 * (q11EdgeS000G031082P03LogY ^ 2)) = q11EdgeS000G031082P03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G031082P03LogY ^ 2) 0 q11EdgeS000G031082P03LogP0 q11EdgeS000G031082P03LogP1 q11EdgeS000G031082P03LogP0_exact hBridge19
theorem q11EdgeS000G031082P03LogP2_exact : (q11EdgeS000G031082P03LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G031082P03LogP2 := by
  have hBridge1 : q11EdgeS000G031082P03LogP2 = N3.frac (2694652988367826728817671474061009624088700625) (15097671623035979479503353958624437994570860979921) := rfl
  have hBridge2 : q11EdgeS000G031082P03LogP1 = N3.frac (51910047085008762577225) (3885572238813220093174089) := rfl
  have hBridge3 : q11EdgeS000G031082P03LogY = N3.frac (-227837764835) (1971185490717) := rfl
  have hInt4 : (1971185490717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1971185490717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3885572238813220093174089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-227837764835 : Int) * (-227837764835 : Int) * (3885572238813220093174089 : Int) = (51910047085008762577225 : Int) * 1971185490717 * 1971185490717 := rfl
  have hBridge8 : (q11EdgeS000G031082P03LogY * q11EdgeS000G031082P03LogY) = N3.frac (51910047085008762577225) (3885572238813220093174089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G031082P03LogY ^ 2) = (q11EdgeS000G031082P03LogY * q11EdgeS000G031082P03LogY) := pow_two q11EdgeS000G031082P03LogY
  have hBridge10 : (q11EdgeS000G031082P03LogY ^ 2) = N3.frac (51910047085008762577225) (3885572238813220093174089) := hBridge9.trans hBridge8
  have hInt11 : (3885572238813220093174089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3885572238813220093174089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (15097671623035979479503353958624437994570860979921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (51910047085008762577225 : Int) * (51910047085008762577225 : Int) * (15097671623035979479503353958624437994570860979921 : Int) = (2694652988367826728817671474061009624088700625 : Int) * 3885572238813220093174089 * 3885572238813220093174089 := rfl
  have hBridge15 : (q11EdgeS000G031082P03LogP1 * (q11EdgeS000G031082P03LogY ^ 2)) = N3.frac (2694652988367826728817671474061009624088700625) (15097671623035979479503353958624437994570860979921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (15097671623035979479503353958624437994570860979921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (15097671623035979479503353958624437994570860979921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2694652988367826728817671474061009624088700625 : Int) * 15097671623035979479503353958624437994570860979921 = (2694652988367826728817671474061009624088700625 : Int) * 15097671623035979479503353958624437994570860979921 := rfl
  have hBridge19 : (q11EdgeS000G031082P03LogP1 * (q11EdgeS000G031082P03LogY ^ 2)) = q11EdgeS000G031082P03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G031082P03LogY ^ 2) 1 q11EdgeS000G031082P03LogP1 q11EdgeS000G031082P03LogP2 q11EdgeS000G031082P03LogP1_exact hBridge19
theorem q11EdgeS000G031082P03LogP3_exact : (q11EdgeS000G031082P03LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G031082P03LogP3 := by
  have hBridge1 : q11EdgeS000G031082P03LogP3 = N3.frac (139879563503933454896952002706985049728318738841411473584476468265625) (58663093729186733064693040899369036671708675152659131880416273369786466969) := rfl
  have hBridge2 : q11EdgeS000G031082P03LogP2 = N3.frac (2694652988367826728817671474061009624088700625) (15097671623035979479503353958624437994570860979921) := rfl
  have hBridge3 : q11EdgeS000G031082P03LogY = N3.frac (-227837764835) (1971185490717) := rfl
  have hInt4 : (1971185490717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1971185490717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3885572238813220093174089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-227837764835 : Int) * (-227837764835 : Int) * (3885572238813220093174089 : Int) = (51910047085008762577225 : Int) * 1971185490717 * 1971185490717 := rfl
  have hBridge8 : (q11EdgeS000G031082P03LogY * q11EdgeS000G031082P03LogY) = N3.frac (51910047085008762577225) (3885572238813220093174089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G031082P03LogY ^ 2) = (q11EdgeS000G031082P03LogY * q11EdgeS000G031082P03LogY) := pow_two q11EdgeS000G031082P03LogY
  have hBridge10 : (q11EdgeS000G031082P03LogY ^ 2) = N3.frac (51910047085008762577225) (3885572238813220093174089) := hBridge9.trans hBridge8
  have hInt11 : (15097671623035979479503353958624437994570860979921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3885572238813220093174089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (58663093729186733064693040899369036671708675152659131880416273369786466969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2694652988367826728817671474061009624088700625 : Int) * (51910047085008762577225 : Int) * (58663093729186733064693040899369036671708675152659131880416273369786466969 : Int) = (139879563503933454896952002706985049728318738841411473584476468265625 : Int) * 15097671623035979479503353958624437994570860979921 * 3885572238813220093174089 := rfl
  have hBridge15 : (q11EdgeS000G031082P03LogP2 * (q11EdgeS000G031082P03LogY ^ 2)) = N3.frac (139879563503933454896952002706985049728318738841411473584476468265625) (58663093729186733064693040899369036671708675152659131880416273369786466969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (58663093729186733064693040899369036671708675152659131880416273369786466969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (58663093729186733064693040899369036671708675152659131880416273369786466969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (139879563503933454896952002706985049728318738841411473584476468265625 : Int) * 58663093729186733064693040899369036671708675152659131880416273369786466969 = (139879563503933454896952002706985049728318738841411473584476468265625 : Int) * 58663093729186733064693040899369036671708675152659131880416273369786466969 := rfl
  have hBridge19 : (q11EdgeS000G031082P03LogP2 * (q11EdgeS000G031082P03LogY ^ 2)) = q11EdgeS000G031082P03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G031082P03LogY ^ 2) 2 q11EdgeS000G031082P03LogP2 q11EdgeS000G031082P03LogP3 q11EdgeS000G031082P03LogP2_exact hBridge19
theorem q11EdgeS000G031082P03LogP4_exact : (q11EdgeS000G031082P03LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G031082P03LogP4 := by
  have hBridge1 : q11EdgeS000G031082P03LogP4 = N3.frac (7261154727719658931884904791994436986128930556690652799847919667808387059567497800875390625) (227939688437025866862417488911843119517532186637550330213419547662803666361271369295344364365166241) := rfl
  have hBridge2 : q11EdgeS000G031082P03LogP3 = N3.frac (139879563503933454896952002706985049728318738841411473584476468265625) (58663093729186733064693040899369036671708675152659131880416273369786466969) := rfl
  have hBridge3 : q11EdgeS000G031082P03LogY = N3.frac (-227837764835) (1971185490717) := rfl
  have hInt4 : (1971185490717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1971185490717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3885572238813220093174089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-227837764835 : Int) * (-227837764835 : Int) * (3885572238813220093174089 : Int) = (51910047085008762577225 : Int) * 1971185490717 * 1971185490717 := rfl
  have hBridge8 : (q11EdgeS000G031082P03LogY * q11EdgeS000G031082P03LogY) = N3.frac (51910047085008762577225) (3885572238813220093174089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G031082P03LogY ^ 2) = (q11EdgeS000G031082P03LogY * q11EdgeS000G031082P03LogY) := pow_two q11EdgeS000G031082P03LogY
  have hBridge10 : (q11EdgeS000G031082P03LogY ^ 2) = N3.frac (51910047085008762577225) (3885572238813220093174089) := hBridge9.trans hBridge8
  have hInt11 : (58663093729186733064693040899369036671708675152659131880416273369786466969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3885572238813220093174089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (227939688437025866862417488911843119517532186637550330213419547662803666361271369295344364365166241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (139879563503933454896952002706985049728318738841411473584476468265625 : Int) * (51910047085008762577225 : Int) * (227939688437025866862417488911843119517532186637550330213419547662803666361271369295344364365166241 : Int) = (7261154727719658931884904791994436986128930556690652799847919667808387059567497800875390625 : Int) * 58663093729186733064693040899369036671708675152659131880416273369786466969 * 3885572238813220093174089 := rfl
  have hBridge15 : (q11EdgeS000G031082P03LogP3 * (q11EdgeS000G031082P03LogY ^ 2)) = N3.frac (7261154727719658931884904791994436986128930556690652799847919667808387059567497800875390625) (227939688437025866862417488911843119517532186637550330213419547662803666361271369295344364365166241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (227939688437025866862417488911843119517532186637550330213419547662803666361271369295344364365166241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (227939688437025866862417488911843119517532186637550330213419547662803666361271369295344364365166241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7261154727719658931884904791994436986128930556690652799847919667808387059567497800875390625 : Int) * 227939688437025866862417488911843119517532186637550330213419547662803666361271369295344364365166241 = (7261154727719658931884904791994436986128930556690652799847919667808387059567497800875390625 : Int) * 227939688437025866862417488911843119517532186637550330213419547662803666361271369295344364365166241 := rfl
  have hBridge19 : (q11EdgeS000G031082P03LogP3 * (q11EdgeS000G031082P03LogY ^ 2)) = q11EdgeS000G031082P03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G031082P03LogY ^ 2) 3 q11EdgeS000G031082P03LogP3 q11EdgeS000G031082P03LogP4 q11EdgeS000G031082P03LogP3_exact hBridge19
theorem q11EdgeS000G031082P03LogP5_exact : (q11EdgeS000G031082P03LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G031082P03LogP5 := by
  have hBridge1 : q11EdgeS000G031082P03LogP5 = N3.frac (376926883807461476263330532912714657501069900894368399627302254880825260884398277917187632436097766407953603515625) (885676125514642454237324552995104619282565947352931628186565307112989965092857636750359586836811100149740939514447838729449) := rfl
  have hBridge2 : q11EdgeS000G031082P03LogP4 = N3.frac (7261154727719658931884904791994436986128930556690652799847919667808387059567497800875390625) (227939688437025866862417488911843119517532186637550330213419547662803666361271369295344364365166241) := rfl
  have hBridge3 : q11EdgeS000G031082P03LogY = N3.frac (-227837764835) (1971185490717) := rfl
  have hInt4 : (1971185490717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1971185490717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3885572238813220093174089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-227837764835 : Int) * (-227837764835 : Int) * (3885572238813220093174089 : Int) = (51910047085008762577225 : Int) * 1971185490717 * 1971185490717 := rfl
  have hBridge8 : (q11EdgeS000G031082P03LogY * q11EdgeS000G031082P03LogY) = N3.frac (51910047085008762577225) (3885572238813220093174089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G031082P03LogY ^ 2) = (q11EdgeS000G031082P03LogY * q11EdgeS000G031082P03LogY) := pow_two q11EdgeS000G031082P03LogY
  have hBridge10 : (q11EdgeS000G031082P03LogY ^ 2) = N3.frac (51910047085008762577225) (3885572238813220093174089) := hBridge9.trans hBridge8
  have hInt11 : (227939688437025866862417488911843119517532186637550330213419547662803666361271369295344364365166241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3885572238813220093174089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (885676125514642454237324552995104619282565947352931628186565307112989965092857636750359586836811100149740939514447838729449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7261154727719658931884904791994436986128930556690652799847919667808387059567497800875390625 : Int) * (51910047085008762577225 : Int) * (885676125514642454237324552995104619282565947352931628186565307112989965092857636750359586836811100149740939514447838729449 : Int) = (376926883807461476263330532912714657501069900894368399627302254880825260884398277917187632436097766407953603515625 : Int) * 227939688437025866862417488911843119517532186637550330213419547662803666361271369295344364365166241 * 3885572238813220093174089 := rfl
  have hBridge15 : (q11EdgeS000G031082P03LogP4 * (q11EdgeS000G031082P03LogY ^ 2)) = N3.frac (376926883807461476263330532912714657501069900894368399627302254880825260884398277917187632436097766407953603515625) (885676125514642454237324552995104619282565947352931628186565307112989965092857636750359586836811100149740939514447838729449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (885676125514642454237324552995104619282565947352931628186565307112989965092857636750359586836811100149740939514447838729449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (885676125514642454237324552995104619282565947352931628186565307112989965092857636750359586836811100149740939514447838729449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (376926883807461476263330532912714657501069900894368399627302254880825260884398277917187632436097766407953603515625 : Int) * 885676125514642454237324552995104619282565947352931628186565307112989965092857636750359586836811100149740939514447838729449 = (376926883807461476263330532912714657501069900894368399627302254880825260884398277917187632436097766407953603515625 : Int) * 885676125514642454237324552995104619282565947352931628186565307112989965092857636750359586836811100149740939514447838729449 := rfl
  have hBridge19 : (q11EdgeS000G031082P03LogP4 * (q11EdgeS000G031082P03LogY ^ 2)) = q11EdgeS000G031082P03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G031082P03LogY ^ 2) 4 q11EdgeS000G031082P03LogP4 q11EdgeS000G031082P03LogP5 q11EdgeS000G031082P03LogP4_exact hBridge19
theorem q11EdgeS000G031082P03LogP6_exact : (q11EdgeS000G031082P03LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G031082P03LogP6 := by
  have hBridge1 : q11EdgeS000G031082P03LogP6 = N3.frac (19566292286050952158080639305634130004280535059673689786516066502059644253393333213094356042245414676684239098547314987508147695556640625) (3441358565879347803993817427024882165863481723582783363445123227597422312157766954114359498157201581307177486269413970438063124111204227415328046961) := rfl
  have hBridge2 : q11EdgeS000G031082P03LogP5 = N3.frac (376926883807461476263330532912714657501069900894368399627302254880825260884398277917187632436097766407953603515625) (885676125514642454237324552995104619282565947352931628186565307112989965092857636750359586836811100149740939514447838729449) := rfl
  have hBridge3 : q11EdgeS000G031082P03LogY = N3.frac (-227837764835) (1971185490717) := rfl
  have hInt4 : (1971185490717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1971185490717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3885572238813220093174089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-227837764835 : Int) * (-227837764835 : Int) * (3885572238813220093174089 : Int) = (51910047085008762577225 : Int) * 1971185490717 * 1971185490717 := rfl
  have hBridge8 : (q11EdgeS000G031082P03LogY * q11EdgeS000G031082P03LogY) = N3.frac (51910047085008762577225) (3885572238813220093174089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G031082P03LogY ^ 2) = (q11EdgeS000G031082P03LogY * q11EdgeS000G031082P03LogY) := pow_two q11EdgeS000G031082P03LogY
  have hBridge10 : (q11EdgeS000G031082P03LogY ^ 2) = N3.frac (51910047085008762577225) (3885572238813220093174089) := hBridge9.trans hBridge8
  have hInt11 : (885676125514642454237324552995104619282565947352931628186565307112989965092857636750359586836811100149740939514447838729449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3885572238813220093174089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3441358565879347803993817427024882165863481723582783363445123227597422312157766954114359498157201581307177486269413970438063124111204227415328046961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (376926883807461476263330532912714657501069900894368399627302254880825260884398277917187632436097766407953603515625 : Int) * (51910047085008762577225 : Int) * (3441358565879347803993817427024882165863481723582783363445123227597422312157766954114359498157201581307177486269413970438063124111204227415328046961 : Int) = (19566292286050952158080639305634130004280535059673689786516066502059644253393333213094356042245414676684239098547314987508147695556640625 : Int) * 885676125514642454237324552995104619282565947352931628186565307112989965092857636750359586836811100149740939514447838729449 * 3885572238813220093174089 := rfl
  have hBridge15 : (q11EdgeS000G031082P03LogP5 * (q11EdgeS000G031082P03LogY ^ 2)) = N3.frac (19566292286050952158080639305634130004280535059673689786516066502059644253393333213094356042245414676684239098547314987508147695556640625) (3441358565879347803993817427024882165863481723582783363445123227597422312157766954114359498157201581307177486269413970438063124111204227415328046961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3441358565879347803993817427024882165863481723582783363445123227597422312157766954114359498157201581307177486269413970438063124111204227415328046961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3441358565879347803993817427024882165863481723582783363445123227597422312157766954114359498157201581307177486269413970438063124111204227415328046961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (19566292286050952158080639305634130004280535059673689786516066502059644253393333213094356042245414676684239098547314987508147695556640625 : Int) * 3441358565879347803993817427024882165863481723582783363445123227597422312157766954114359498157201581307177486269413970438063124111204227415328046961 = (19566292286050952158080639305634130004280535059673689786516066502059644253393333213094356042245414676684239098547314987508147695556640625 : Int) * 3441358565879347803993817427024882165863481723582783363445123227597422312157766954114359498157201581307177486269413970438063124111204227415328046961 := rfl
  have hBridge19 : (q11EdgeS000G031082P03LogP5 * (q11EdgeS000G031082P03LogY ^ 2)) = q11EdgeS000G031082P03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G031082P03LogY ^ 2) 5 q11EdgeS000G031082P03LogP5 q11EdgeS000G031082P03LogP6 q11EdgeS000G031082P03LogP5_exact hBridge19
def q11EdgeS000G031082P03LogPositive : QI := ⟨((1268933526471 : Rat) / 1099511627776), ((317233381619 : Rat) / 274877906944)⟩
theorem q11EdgeS000G031082P03LogPositive_exact : logPos q11EdgeS000G031082P03LogArgument q11EdgeS000G031082P03LogK = q11EdgeS000G031082P03LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G031082P03LogArgument q11EdgeS000G031082P03LogK q11EdgeS000G031082P03LogDown q11EdgeS000G031082P03LogUp q11EdgeS000G031082P03LogY q11EdgeS000G031082P03LogH0 q11EdgeS000G031082P03LogP6 q11EdgeS000G031082P03LogPositive
    q11EdgeS000G031082P03LogDown_exact q11EdgeS000G031082P03LogUp_exact q11EdgeS000G031082P03LogY_exact q11EdgeS000G031082P03LogH0_exact q11EdgeS000G031082P03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G031082P03LogDown = N3.frac (871673862941) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G031082P03LogUp = N3.frac (435836931471) (549755813888) := rfl
  have hBridge6 : q11EdgeS000G031082P03LogY = N3.frac (-227837764835) (1971185490717) := rfl
  have hBridge7 : q11EdgeS000G031082P03LogH0 = N3.frac (22834405586301113835711646037678122099998229715712222477887538598430505463382224815297865159961667484581382324609573088076116) (22732353888209156325424663526874351894919192648725245123455176215900075770716679343259229395478151570510017447537494527389191) := rfl
  have hBridge8 : q11EdgeS000G031082P03LogP6 = N3.frac (19566292286050952158080639305634130004280535059673689786516066502059644253393333213094356042245414676684239098547314987508147695556640625) (3441358565879347803993817427024882165863481723582783363445123227597422312157766954114359498157201581307177486269413970438063124111204227415328046961) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (871673862941 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 871673862940 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G031082P03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1971185490717 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1971185490716 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-227837764835 : Int) * 1 < (0 : Int) * 1971185490717 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 227837764834 rfl
  have hBridge16 : q11EdgeS000G031082P03LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G031082P03LogY) = N3.frac (227837764835) (1971185490717) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-227837764835) (1971185490717))
  have hInt18 : (1971185490717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (22732353888209156325424663526874351894919192648725245123455176215900075770716679343259229395478151570510017447537494527389191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (44809686154282068771664779917636431257187627580338931313184102775692697995937639550019181382064871464367892968288427953228364458176639947 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-227837764835 : Int) * (22834405586301113835711646037678122099998229715712222477887538598430505463382224815297865159961667484581382324609573088076116 : Int) * (44809686154282068771664779917636431257187627580338931313184102775692697995937639550019181382064871464367892968288427953228364458176639947 : Int) = (-5202539930118683471599434834803267532443813015884750249452142006766195003856262041186936312792886053966518974493621546430830859788180860 : Int) * 1971185490717 * 22732353888209156325424663526874351894919192648725245123455176215900075770716679343259229395478151570510017447537494527389191 := rfl
  have hBridge22 : (q11EdgeS000G031082P03LogY * q11EdgeS000G031082P03LogH0) = N3.frac (-5202539930118683471599434834803267532443813015884750249452142006766195003856262041186936312792886053966518974493621546430830859788180860) (44809686154282068771664779917636431257187627580338931313184102775692697995937639550019181382064871464367892968288427953228364458176639947) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (44809686154282068771664779917636431257187627580338931313184102775692697995937639550019181382064871464367892968288427953228364458176639947 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (44809686154282068771664779917636431257187627580338931313184102775692697995937639550019181382064871464367892968288427953228364458176639947 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-5202539930118683471599434834803267532443813015884750249452142006766195003856262041186936312792886053966518974493621546430830859788180860 : Int) * (44809686154282068771664779917636431257187627580338931313184102775692697995937639550019181382064871464367892968288427953228364458176639947 : Int) = (-10405079860237366943198869669606535064887626031769500498904284013532390007712524082373872625585772107933037948987243092861661719576361720 : Int) * 1 * 44809686154282068771664779917636431257187627580338931313184102775692697995937639550019181382064871464367892968288427953228364458176639947 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G031082P03LogY * q11EdgeS000G031082P03LogH0)) = N3.frac (-10405079860237366943198869669606535064887626031769500498904284013532390007712524082373872625585772107933037948987243092861661719576361720) (44809686154282068771664779917636431257187627580338931313184102775692697995937639550019181382064871464367892968288427953228364458176639947) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1971185490717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (3441358565879347803993817427024882165863481723582783363445123227597422312157766954114359498157201581307177486269413970438063124111204227415328046961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6783556073416033573631469337324148689486709007330689775645278989092159777314992608568840149511153256256477027586189306985968790756166179495488280816352005561037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (227837764835 : Int) * (19566292286050952158080639305634130004280535059673689786516066502059644253393333213094356042245414676684239098547314987508147695556640625 : Int) * (6783556073416033573631469337324148689486709007330689775645278989092159777314992608568840149511153256256477027586189306985968790756166179495488280816352005561037 : Int) = (4457940300562151388620612443083526602465086090293906825416988913645486270548389403361786834618872114463441225285735542244552317306681061141357421875 : Int) * 1971185490717 * 3441358565879347803993817427024882165863481723582783363445123227597422312157766954114359498157201581307177486269413970438063124111204227415328046961 := rfl
  have hBridge32 : ((-q11EdgeS000G031082P03LogY) * q11EdgeS000G031082P03LogP6) = N3.frac (4457940300562151388620612443083526602465086090293906825416988913645486270548389403361786834618872114463441225285735542244552317306681061141357421875) (6783556073416033573631469337324148689486709007330689775645278989092159777314992608568840149511153256256477027586189306985968790756166179495488280816352005561037) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1971185490717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1971185490717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3885572238813220093174089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-227837764835 : Int) * (-227837764835 : Int) * (3885572238813220093174089 : Int) = (51910047085008762577225 : Int) * 1971185490717 * 1971185490717 := rfl
  have hBridge37 : (q11EdgeS000G031082P03LogY * q11EdgeS000G031082P03LogY) = N3.frac (51910047085008762577225) (3885572238813220093174089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G031082P03LogY ^ 2) = (q11EdgeS000G031082P03LogY * q11EdgeS000G031082P03LogY) := pow_two q11EdgeS000G031082P03LogY
  have hBridge39 : (q11EdgeS000G031082P03LogY ^ 2) = N3.frac (51910047085008762577225) (3885572238813220093174089) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3885572238813220093174089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3885572238813220093174089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3885572238813220093174089 - (51910047085008762577225 : Int) * 1) * (3885572238813220093174089 : Int) = (3833662191728211330596864 : Int) * 1 * 3885572238813220093174089 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G031082P03LogY ^ 2)) = N3.frac (3833662191728211330596864) (3885572238813220093174089) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (6783556073416033573631469337324148689486709007330689775645278989092159777314992608568840149511153256256477027586189306985968790756166179495488280816352005561037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3885572238813220093174089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (6692929855826426531580416801638978012525755121197837708561553472879030184088199529923996827777426602636987345141555842203735294446782910464547224092252267610112 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3833662191728211330596864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (4457940300562151388620612443083526602465086090293906825416988913645486270548389403361786834618872114463441225285735542244552317306681061141357421875 : Int) * 3885572238813220093174089 * (6692929855826426531580416801638978012525755121197837708561553472879030184088199529923996827777426602636987345141555842203735294446782910464547224092252267610112 : Int) = (4457940300562151388620612443083526602465086090293906825416988913645486270548389403361786834618872114463441225285735542244552317306681061141357421875 : Int) * 6783556073416033573631469337324148689486709007330689775645278989092159777314992608568840149511153256256477027586189306985968790756166179495488280816352005561037 * (3833662191728211330596864 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G031082P03LogY) * q11EdgeS000G031082P03LogP6) / ((1 : Rat) - (q11EdgeS000G031082P03LogY ^ 2))) = N3.frac (4457940300562151388620612443083526602465086090293906825416988913645486270548389403361786834618872114463441225285735542244552317306681061141357421875) (6692929855826426531580416801638978012525755121197837708561553472879030184088199529923996827777426602636987345141555842203735294446782910464547224092252267610112) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (6692929855826426531580416801638978012525755121197837708561553472879030184088199529923996827777426602636987345141555842203735294446782910464547224092252267610112 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (3346464927913213265790208400819489006262877560598918854280776736439515092044099764961998413888713301318493672570777921101867647223391455232273612046126133805056 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (4457940300562151388620612443083526602465086090293906825416988913645486270548389403361786834618872114463441225285735542244552317306681061141357421875 : Int) * (3346464927913213265790208400819489006262877560598918854280776736439515092044099764961998413888713301318493672570777921101867647223391455232273612046126133805056 : Int) = (4457940300562151388620612443083526602465086090293906825416988913645486270548389403361786834618872114463441225285735542244552317306681061141357421875 : Int) * 1 * 6692929855826426531580416801638978012525755121197837708561553472879030184088199529923996827777426602636987345141555842203735294446782910464547224092252267610112 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G031082P03LogY) * q11EdgeS000G031082P03LogP6) / ((1 : Rat) - (q11EdgeS000G031082P03LogY ^ 2)))) = N3.frac (4457940300562151388620612443083526602465086090293906825416988913645486270548389403361786834618872114463441225285735542244552317306681061141357421875) (3346464927913213265790208400819489006262877560598918854280776736439515092044099764961998413888713301318493672570777921101867647223391455232273612046126133805056) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS000G031082P03LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS000G031082P03LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS000G031082P03LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G031082P03LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((435836931471 : Int) * 1099511627776 - (871673862941 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS000G031082P03LogUp - q11EdgeS000G031082P03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (871673862941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (871673862941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (871673862941 : Int) = (1 : Int) * 1099511627776 * (871673862941 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G031082P03LogUp - q11EdgeS000G031082P03LogDown) / q11EdgeS000G031082P03LogDown) = N3.frac (1) (871673862941) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (44809686154282068771664779917636431257187627580338931313184102775692697995937639550019181382064871464367892968288427953228364458176639947 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (3346464927913213265790208400819489006262877560598918854280776736439515092044099764961998413888713301318493672570777921101867647223391455232273612046126133805056 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (36811114207045345923692292409014379068891653166588107397088544100834666012485097414581982552775846314503430398278557132120544119457306007555009732507387471855616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-10405079860237366943198869669606535064887626031769500498904284013532390007712524082373872625585772107933037948987243092861661719576361720 : Int) * 3346464927913213265790208400819489006262877560598918854280776736439515092044099764961998413888713301318493672570777921101867647223391455232273612046126133805056 - (4457940300562151388620612443083526602465086090293906825416988913645486270548389403361786834618872114463441225285735542244552317306681061141357421875 : Int) * 44809686154282068771664779917636431257187627580338931313184102775692697995937639550019181382064871464367892968288427953228364458176639947) * (36811114207045345923692292409014379068891653166588107397088544100834666012485097414581982552775846314503430398278557132120544119457306007555009732507387471855616 : Int) = (-8547763127642891983061505650149005546422856479309027722931426286402518151565214978437831324909245885228450091414746707542029891502340470812723659945879180564785 : Int) * 44809686154282068771664779917636431257187627580338931313184102775692697995937639550019181382064871464367892968288427953228364458176639947 * 3346464927913213265790208400819489006262877560598918854280776736439515092044099764961998413888713301318493672570777921101867647223391455232273612046126133805056 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G031082P03LogY * q11EdgeS000G031082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS000G031082P03LogY) * q11EdgeS000G031082P03LogP6) / ((1 : Rat) - (q11EdgeS000G031082P03LogY ^ 2))))) = N3.frac (-8547763127642891983061505650149005546422856479309027722931426286402518151565214978437831324909245885228450091414746707542029891502340470812723659945879180564785) (36811114207045345923692292409014379068891653166588107397088544100834666012485097414581982552775846314503430398278557132120544119457306007555009732507387471855616) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G031082P03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (36811114207045345923692292409014379068891653166588107397088544100834666012485097414581982552775846314503430398278557132120544119457306007555009732507387471855616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (17552907088778183900686403469569386991926027854246190737289688158433278089754627902308455730808184773685183714999464574871322688797619823243622652295774208000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-8547763127642891983061505650149005546422856479309027722931426286402518151565214978437831324909245885228450091414746707542029891502340470812723659945879180564785 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 36811114207045345923692292409014379068891653166588107397088544100834666012485097414581982552775846314503430398278557132120544119457306007555009732507387471855616) * (17552907088778183900686403469569386991926027854246190737289688158433278089754627902308455730808184773685183714999464574871322688797619823243622652295774208000000000000000000000 : Int) = (20257605039655859377145372076569462778001254735981720060326745084050270679951858219189355735512400675415599472050044828318822715966982632102368243702653149908974245767004280347 : Int) * 36811114207045345923692292409014379068891653166588107397088544100834666012485097414581982552775846314503430398278557132120544119457306007555009732507387471855616 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G031082P03LogY * q11EdgeS000G031082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS000G031082P03LogY) * q11EdgeS000G031082P03LogP6) / ((1 : Rat) - (q11EdgeS000G031082P03LogY ^ 2))))) + ((q11EdgeS000G031082P03LogK : Rat) * L2.lo)) = N3.frac (20257605039655859377145372076569462778001254735981720060326745084050270679951858219189355735512400675415599472050044828318822715966982632102368243702653149908974245767004280347) (17552907088778183900686403469569386991926027854246190737289688158433278089754627902308455730808184773685183714999464574871322688797619823243622652295774208000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (44809686154282068771664779917636431257187627580338931313184102775692697995937639550019181382064871464367892968288427953228364458176639947 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3346464927913213265790208400819489006262877560598918854280776736439515092044099764961998413888713301318493672570777921101867647223391455232273612046126133805056 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (36811114207045345923692292409014379068891653166588107397088544100834666012485097414581982552775846314503430398278557132120544119457306007555009732507387471855616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-10405079860237366943198869669606535064887626031769500498904284013532390007712524082373872625585772107933037948987243092861661719576361720 : Int) * 3346464927913213265790208400819489006262877560598918854280776736439515092044099764961998413888713301318493672570777921101867647223391455232273612046126133805056 + (4457940300562151388620612443083526602465086090293906825416988913645486270548389403361786834618872114463441225285735542244552317306681061141357421875 : Int) * 44809686154282068771664779917636431257187627580338931313184102775692697995937639550019181382064871464367892968288427953228364458176639947) * (36811114207045345923692292409014379068891653166588107397088544100834666012485097414581982552775846314503430398278557132120544119457306007555009732507387471855616 : Int) = (-8547763127544817296449138319599352072675018894054795828944960336243344395465014280485766758035286574866834904896551000585743709572960319831976676600769317283535 : Int) * 44809686154282068771664779917636431257187627580338931313184102775692697995937639550019181382064871464367892968288427953228364458176639947 * 3346464927913213265790208400819489006262877560598918854280776736439515092044099764961998413888713301318493672570777921101867647223391455232273612046126133805056 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G031082P03LogY * q11EdgeS000G031082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS000G031082P03LogY) * q11EdgeS000G031082P03LogP6) / ((1 : Rat) - (q11EdgeS000G031082P03LogY ^ 2))))) = N3.frac (-8547763127544817296449138319599352072675018894054795828944960336243344395465014280485766758035286574866834904896551000585743709572960319831976676600769317283535) (36811114207045345923692292409014379068891653166588107397088544100834666012485097414581982552775846314503430398278557132120544119457306007555009732507387471855616) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (36811114207045345923692292409014379068891653166588107397088544100834666012485097414581982552775846314503430398278557132120544119457306007555009732507387471855616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (871673862941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (36811114207045345923692292409014379068891653166588107397088544100834666012485097414581982552775846314503430398278557132120544119457306007555009732507387471855616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-8547763127544817296449138319599352072675018894054795828944960336243344395465014280485766758035286574866834904896551000585743709572960319831976676600769317283535 : Int) * 871673862941 + (1 : Int) * 36811114207045345923692292409014379068891653166588107397088544100834666012485097414581982552775846314503430398278557132120544119457306007555009732507387471855616) * (36811114207045345923692292409014379068891653166588107397088544100834666012485097414581982552775846314503430398278557132120544119457306007555009732507387471855616 : Int) = (-8547763127502586921337458576535538999218462413132953062230069367173107272528613173474791986237833363758191641871566410773908720629373274975121835176999971825359 : Int) * 36811114207045345923692292409014379068891653166588107397088544100834666012485097414581982552775846314503430398278557132120544119457306007555009732507387471855616 * 871673862941 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G031082P03LogY * q11EdgeS000G031082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS000G031082P03LogY) * q11EdgeS000G031082P03LogP6) / ((1 : Rat) - (q11EdgeS000G031082P03LogY ^ 2))))) + ((q11EdgeS000G031082P03LogUp - q11EdgeS000G031082P03LogDown) / q11EdgeS000G031082P03LogDown)) = N3.frac (-8547763127502586921337458576535538999218462413132953062230069367173107272528613173474791986237833363758191641871566410773908720629373274975121835176999971825359) (36811114207045345923692292409014379068891653166588107397088544100834666012485097414581982552775846314503430398278557132120544119457306007555009732507387471855616) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G031082P03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (36811114207045345923692292409014379068891653166588107397088544100834666012485097414581982552775846314503430398278557132120544119457306007555009732507387471855616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (17552907088778183900686403469569386991926027854246190737289688158433278089754627902308455730808184773685183714999464574871322688797619823243622652295774208000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-8547763127502586921337458576535538999218462413132953062230069367173107272528613173474791986237833363758191641871566410773908720629373274975121835176999971825359 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 36811114207045345923692292409014379068891653166588107397088544100834666012485097414581982552775846314503430398278557132120544119457306007555009732507387471855616) * (17552907088778183900686403469569386991926027854246190737289688158433278089754627902308455730808184773685183714999464574871322688797619823243622652295774208000000000000000000000 : Int) = (20257605039722762044094486543249778386527379046949214747807261625322714019219006662966778006619303139471339072540963936422159065296704230776113834393167628952236736738099735013 : Int) * 36811114207045345923692292409014379068891653166588107397088544100834666012485097414581982552775846314503430398278557132120544119457306007555009732507387471855616 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G031082P03LogY * q11EdgeS000G031082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS000G031082P03LogY) * q11EdgeS000G031082P03LogP6) / ((1 : Rat) - (q11EdgeS000G031082P03LogY ^ 2))))) + ((q11EdgeS000G031082P03LogUp - q11EdgeS000G031082P03LogDown) / q11EdgeS000G031082P03LogDown)) + ((q11EdgeS000G031082P03LogK : Rat) * L2.hi)) = N3.frac (20257605039722762044094486543249778386527379046949214747807261625322714019219006662966778006619303139471339072540963936422159065296704230776113834393167628952236736738099735013) (17552907088778183900686403469569386991926027854246190737289688158433278089754627902308455730808184773685183714999464574871322688797619823243622652295774208000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (17552907088778183900686403469569386991926027854246190737289688158433278089754627902308455730808184773685183714999464574871322688797619823243622652295774208000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1268933526471 : Int) * 17552907088778183900686403469569386991926027854246190737289688158433278089754627902308455730808184773685183714999464574871322688797619823243622652295774208000000000000000000000 ≤ (20257605039655859377145372076569462778001254735981720060326745084050270679951858219189355735512400675415599472050044828318822715966982632102368243702653149908974245767004280347 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14199806832305151971455357483593189069698137222712890207289725534315520728171111829342012317220386978819804050292915388664970554290074759179396297742959225740753915489416118272 rfl
  have hInt115 : (20257605039655859377145372076569462778001254735981720060326745084050270679951858219189355735512400675415599472050044828318822715966982632102368243702653149908974245767004280347 : Int) * 1099511627776 < ((1268933526471 : Int)+1) * 17552907088778183900686403469569386991926027854246190737289688158433278089754627902308455730808184773685183714999464574871322688797619823243622652295774208000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3353100256473031929231045985976197922227890631533300529999962624117757361583516072966443413587797794865379664706549186206352134507545064064226354552814982259246084510583881727 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G031082P03LogY * q11EdgeS000G031082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS000G031082P03LogY) * q11EdgeS000G031082P03LogP6) / ((1 : Rat) - (q11EdgeS000G031082P03LogY ^ 2))))) + ((q11EdgeS000G031082P03LogK : Rat) * L2.lo))) = N3.frac (1268933526471) 1099511627776 := root129_rdn_cert (1268933526471 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (17552907088778183900686403469569386991926027854246190737289688158433278089754627902308455730808184773685183714999464574871322688797619823243622652295774208000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1268933526476 : Int)-1) * 17552907088778183900686403469569386991926027854246190737289688158433278089754627902308455730808184773685183714999464574871322688797619823243622652295774208000000000000000000000 < (20257605039722762044094486543249778386527379046949214747807261625322714019219006662966778006619303139471339072540963936422159065296704230776113834393167628952236736738099735013 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17548438716968859390133673353294566474390519062063277837888635150933812708691379762173290957179226815433466447336518557131241293774612641235112384314042967014420241177890521087 rfl
  have hInt119 : (20257605039722762044094486543249778386527379046949214747807261625322714019219006662966778006619303139471339072540963936422159065296704230776113834393167628952236736738099735013 : Int) * 1099511627776 ≤ (1268933526476 : Int) * 17552907088778183900686403469569386991926027854246190737289688158433278089754627902308455730808184773685183714999464574871322688797619823243622652295774208000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4468371809324510552730116274820517535508792182912899401053007499465381063248140135164773628957958251717267662946017740081395023007182008510267981731240985579758822109478912 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G031082P03LogY * q11EdgeS000G031082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS000G031082P03LogY) * q11EdgeS000G031082P03LogP6) / ((1 : Rat) - (q11EdgeS000G031082P03LogY ^ 2))))) + ((q11EdgeS000G031082P03LogUp - q11EdgeS000G031082P03LogDown) / q11EdgeS000G031082P03LogDown)) + ((q11EdgeS000G031082P03LogK : Rat) * L2.hi))) = N3.frac (1268933526476) 1099511627776 := root129_rup_cert (1268933526476 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G031082P03LogPositive.lo = N3.frac (1268933526471) (1099511627776) := rfl
  have hBridge122 : q11EdgeS000G031082P03LogPositive.hi = N3.frac (317233381619) (274877906944) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1268933526471 : Int) * 1099511627776 = (1268933526471 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G031082P03LogY * q11EdgeS000G031082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS000G031082P03LogY) * q11EdgeS000G031082P03LogP6) / ((1 : Rat) - (q11EdgeS000G031082P03LogY ^ 2))))) + ((q11EdgeS000G031082P03LogK : Rat) * L2.lo))) = q11EdgeS000G031082P03LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1268933526476 : Int) * 274877906944 = (317233381619 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G031082P03LogY * q11EdgeS000G031082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS000G031082P03LogY) * q11EdgeS000G031082P03LogP6) / ((1 : Rat) - (q11EdgeS000G031082P03LogY ^ 2))))) + ((q11EdgeS000G031082P03LogUp - q11EdgeS000G031082P03LogDown) / q11EdgeS000G031082P03LogDown)) + ((q11EdgeS000G031082P03LogK : Rat) * L2.hi))) = q11EdgeS000G031082P03LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G031082P03LogValue : QI := ⟨((1268933526471 : Rat) / 1099511627776), ((317233381619 : Rat) / 274877906944)⟩
theorem q11EdgeS000G031082P03LogValue_exact : logI q11EdgeS000G031082P03LogArgument = q11EdgeS000G031082P03LogValue := by
  refine q11LogI082_exact q11EdgeS000G031082P03LogArgument q11EdgeS000G031082P03LogK q11EdgeS000G031082P03LogPositive q11EdgeS000G031082P03LogValue q11EdgeS000G031082P03LogK_exact q11EdgeS000G031082P03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G031082P03LogArgument = N3.frac (4960680682471049924502144374671459159923361) (1564325352618783038634344944624063126562500) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1564325352618783038634344944624063126562500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1564325352618783038634344944624063126562499 rfl
  have hInt7 : (0 : Int) * 1564325352618783038634344944624063126562500 < (4960680682471049924502144374671459159923361 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4960680682471049924502144374671459159923360 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G031082P03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G031082P03LogPositive.lo = N3.frac (1268933526471) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G031082P03LogPositive.hi = N3.frac (317233381619) (274877906944) := rfl
  have hBridge11 : q11EdgeS000G031082P03LogValue.lo = N3.frac (1268933526471) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G031082P03LogValue.hi = N3.frac (317233381619) (274877906944) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1268933526471 : Int) * 1099511627776 = (1268933526471 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G031082P03LogPositive.lo = q11EdgeS000G031082P03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (317233381619 : Int) * 274877906944 = (317233381619 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS000G031082P03LogPositive.hi = q11EdgeS000G031082P03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G031082P03AtanMagnitude : Rat := ((2226184159868973885231 : Rat) / 69172023387500000000)
def q11EdgeS000G031082P03AtanReduced : Rat := ((69172023387500000000 : Rat) / 2226184159868973885231)
def q11EdgeS000G031082P03AtanRatio : Rat := ((69172023387500000000 : Rat) / 2226184159868973885231)
def q11EdgeS000G031082P03AtanDown : Rat := ((17082019853 : Rat) / 549755813888)
def q11EdgeS000G031082P03AtanUp : Rat := ((34164039707 : Rat) / 1099511627776)
def q11EdgeS000G031082P03AtanIndex : Nat := 0
theorem q11EdgeS000G031082P03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G031082P03AtanArgument = q11EdgeS000G031082P03AtanMagnitude := by
  have hBridge1 : q11EdgeS000G031082P03AtanArgument = N3.frac (2226184159868973885231) (69172023387500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (69172023387500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 69172023387499999999 rfl
  have hInt5 : (0 : Int) * 69172023387500000000 ≤ (2226184159868973885231 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2226184159868973885231 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G031082P03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G031082P03AtanMagnitude = N3.frac (2226184159868973885231) (69172023387500000000) := rfl
  have hInt8 : (69172023387500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (69172023387500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2226184159868973885231 : Int) * 69172023387500000000 = (2226184159868973885231 : Int) * 69172023387500000000 := rfl
  have hBridge11 : q11EdgeS000G031082P03AtanArgument = q11EdgeS000G031082P03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G031082P03AtanReduced_exact : q11AtanPArg082 q11EdgeS000G031082P03AtanMagnitude = q11EdgeS000G031082P03AtanReduced := by
  have hBridge1 : q11EdgeS000G031082P03AtanMagnitude = N3.frac (2226184159868973885231) (69172023387500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (69172023387500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 69172023387499999999 rfl
  have hInt5 : (1 : Int) * 69172023387500000000 < (2226184159868973885231 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2157012136481473885230 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G031082P03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (69172023387500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2226184159868973885231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2226184159868973885231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 69172023387500000000 * (2226184159868973885231 : Int) = (69172023387500000000 : Int) * 1 * (2226184159868973885231 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G031082P03AtanMagnitude) = N3.frac (69172023387500000000) (2226184159868973885231) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G031082P03AtanReduced = N3.frac (69172023387500000000) (2226184159868973885231) := rfl
  have hInt14 : (2226184159868973885231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2226184159868973885231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (69172023387500000000 : Int) * 2226184159868973885231 = (69172023387500000000 : Int) * 2226184159868973885231 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G031082P03AtanMagnitude) = q11EdgeS000G031082P03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G031082P03AtanIndex_exact : atIdx q11EdgeS000G031082P03AtanReduced = q11EdgeS000G031082P03AtanIndex := by
  have hBridge1 : q11EdgeS000G031082P03AtanReduced = N3.frac (69172023387500000000) (2226184159868973885231) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (2226184159868973885231 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2226184159868973885230 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (69172023387500000000 : Int) * 8 < (1 : Int) * 2226184159868973885231 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1672807972768973885230 rfl
  have hBridge13 : q11EdgeS000G031082P03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G031082P03AtanIndex]
theorem q11EdgeS000G031082P03AtanRatio_exact : (q11EdgeS000G031082P03AtanReduced - (q11EdgeS000G031082P03AtanIndex : Rat) / 4) / (1 + q11EdgeS000G031082P03AtanReduced * ((q11EdgeS000G031082P03AtanIndex : Rat) / 4)) = q11EdgeS000G031082P03AtanRatio := by
  have hBridge1 : q11EdgeS000G031082P03AtanReduced = N3.frac (69172023387500000000) (2226184159868973885231) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G031082P03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G031082P03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G031082P03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G031082P03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (2226184159868973885231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2226184159868973885231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((69172023387500000000 : Int) * 1 - (0 : Int) * 2226184159868973885231) * (2226184159868973885231 : Int) = (69172023387500000000 : Int) * 2226184159868973885231 * 1 := rfl
  have hBridge16 : (q11EdgeS000G031082P03AtanReduced - ((q11EdgeS000G031082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (69172023387500000000) (2226184159868973885231) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (2226184159868973885231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (69172023387500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 2226184159868973885231 * 1 := rfl
  have hBridge22 : (q11EdgeS000G031082P03AtanReduced * ((q11EdgeS000G031082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G031082P03AtanReduced * ((q11EdgeS000G031082P03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2226184159868973885231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2226184159868973885231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (69172023387500000000 : Int) * 1 * (2226184159868973885231 : Int) = (69172023387500000000 : Int) * 2226184159868973885231 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G031082P03AtanReduced - ((q11EdgeS000G031082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G031082P03AtanReduced * ((q11EdgeS000G031082P03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (69172023387500000000) (2226184159868973885231) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G031082P03AtanRatio = N3.frac (69172023387500000000) (2226184159868973885231) := rfl
  have hInt35 : (2226184159868973885231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (2226184159868973885231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (69172023387500000000 : Int) * 2226184159868973885231 = (69172023387500000000 : Int) * 2226184159868973885231 := rfl
  have hBridge38 : ((q11EdgeS000G031082P03AtanReduced - ((q11EdgeS000G031082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G031082P03AtanReduced * ((q11EdgeS000G031082P03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G031082P03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G031082P03AtanDown_exact : rdn q11EdgeS000G031082P03AtanRatio = q11EdgeS000G031082P03AtanDown := by
  have hBridge1 : q11EdgeS000G031082P03AtanRatio = N3.frac (69172023387500000000) (2226184159868973885231) := rfl
  have hInt2 : 0 < (2226184159868973885231 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (34164039706 : Int) * 2226184159868973885231 ≤ (69172023387500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 717791038691029017914 rfl
  have hInt4 : (69172023387500000000 : Int) * 1099511627776 < ((34164039706 : Int)+1) * 2226184159868973885231 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1508393121177944867316 rfl
  have hBridge5 : (rdn q11EdgeS000G031082P03AtanRatio) = N3.frac (34164039706) 1099511627776 := root129_rdn_cert (34164039706 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G031082P03AtanDown = N3.frac (17082019853) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (34164039706 : Int) * 549755813888 = (17082019853 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G031082P03AtanRatio) = q11EdgeS000G031082P03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G031082P03AtanUp_exact : rup q11EdgeS000G031082P03AtanRatio = q11EdgeS000G031082P03AtanUp := by
  have hBridge1 : q11EdgeS000G031082P03AtanRatio = N3.frac (69172023387500000000) (2226184159868973885231) := rfl
  have hInt2 : 0 < (2226184159868973885231 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((34164039707 : Int)-1) * 2226184159868973885231 < (69172023387500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 717791038691029017913 rfl
  have hInt4 : (69172023387500000000 : Int) * 1099511627776 ≤ (34164039707 : Int) * 2226184159868973885231 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1508393121177944867317 rfl
  have hBridge5 : (rup q11EdgeS000G031082P03AtanRatio) = N3.frac (34164039707) 1099511627776 := root129_rup_cert (34164039707 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G031082P03AtanUp = N3.frac (34164039707) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (34164039707 : Int) * 1099511627776 = (34164039707 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G031082P03AtanRatio) = q11EdgeS000G031082P03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G031082P03AtanH0 : Rat := ((8734978497602027864145762991068352739359530837510992687028172428458409217870731795940158242765913851354676124491170603437 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS000G031082P03AtanH1 : Rat := ((9631394081816924426823870463097895868897096487493228197007382698926974794126879432608787696801947 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS000G031082P03AtanH2 : Rat := ((19118457183335179635193024056274085109218255610620717739029652867348396637 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS000G031082P03AtanH3 : Rat := ((9036256134422217467543463866329752946903772083375 : Rat) / (693 * 2 ^ 156))
def q11EdgeS000G031082P03AtanH4 : Rat := ((3321919845319905655167503 : Rat) / (99 * 2 ^ 78))
def q11EdgeS000G031082P03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G031082P03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G031082P03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G031082P03AtanP1 : Rat := ((291795402258286141609 : Rat) / (1 * 2 ^ 78))
def q11EdgeS000G031082P03AtanP2 : Rat := ((85144556779075021110365894583264401108881 : Rat) / (1 * 2 ^ 156))
def q11EdgeS000G031082P03AtanP3 : Rat := ((24844790195453680022533414407559888259992172311459014593529529 : Rat) / (1 * 2 ^ 234))
def q11EdgeS000G031082P03AtanP4 : Rat := ((7249595549105130133223350701786769218504790575744007196711847410129623502417072161 : Rat) / (1 * 2 ^ 312))
def q11EdgeS000G031082P03AtanP5 : Rat := ((2115398649461012250090364928632951837381998208668364630946931876544463701337177379873154175955217647049 : Rat) / (1 * 2 ^ 390))
def q11EdgeS000G031082P03AtanP6 : Rat := ((617263599856111307976216932228477210838896571915388871321243185970112427035329068253928211175100553266416116726113794961841 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS000G031082P03AtanH6_exact : hsum (-q11EdgeS000G031082P03AtanDown ^ 2) 6 0 = q11EdgeS000G031082P03AtanH6 := by
  have hBridge1 : q11EdgeS000G031082P03AtanDown = N3.frac (17082019853) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (17082019853 : Int) * (17082019853 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (291795402258286141609 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G031082P03AtanDown * q11EdgeS000G031082P03AtanDown) = N3.frac (291795402258286141609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G031082P03AtanDown ^ 2) = (q11EdgeS000G031082P03AtanDown * q11EdgeS000G031082P03AtanDown) := pow_two q11EdgeS000G031082P03AtanDown
  have hBridge8 : (q11EdgeS000G031082P03AtanDown ^ 2) = N3.frac (291795402258286141609) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G031082P03AtanDown ^ 2)) = N3.frac (-291795402258286141609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (291795402258286141609) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G031082P03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G031082P03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G031082P03AtanH5_exact : hsum (-q11EdgeS000G031082P03AtanDown ^ 2) 5 1 = q11EdgeS000G031082P03AtanH5 := by
  have hBridge1 : q11EdgeS000G031082P03AtanDown = N3.frac (17082019853) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (17082019853 : Int) * (17082019853 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (291795402258286141609 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G031082P03AtanDown * q11EdgeS000G031082P03AtanDown) = N3.frac (291795402258286141609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G031082P03AtanDown ^ 2) = (q11EdgeS000G031082P03AtanDown * q11EdgeS000G031082P03AtanDown) := pow_two q11EdgeS000G031082P03AtanDown
  have hBridge8 : (q11EdgeS000G031082P03AtanDown ^ 2) = N3.frac (291795402258286141609) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G031082P03AtanDown ^ 2)) = N3.frac (-291795402258286141609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (291795402258286141609) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G031082P03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G031082P03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-291795402258286141609 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G031082P03AtanDown ^ 2)) * q11EdgeS000G031082P03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G031082P03AtanDown ^ 2)) * q11EdgeS000G031082P03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G031082P03AtanDown ^ 2)) * q11EdgeS000G031082P03AtanH6)) = q11EdgeS000G031082P03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G031082P03AtanDown ^ 2) 5 0 q11EdgeS000G031082P03AtanH6 q11EdgeS000G031082P03AtanH5 q11EdgeS000G031082P03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_aed8b533f394f36a : q11EdgeS000G031082P03AtanH4 = N3.frac (3321919845319905655167503) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS000G031082P03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G031082P03AtanH4_exact : hsum (-q11EdgeS000G031082P03AtanDown ^ 2) 4 2 = q11EdgeS000G031082P03AtanH4 := by
  have hBridge1 : q11EdgeS000G031082P03AtanDown = N3.frac (17082019853) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (17082019853 : Int) * (17082019853 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (291795402258286141609 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G031082P03AtanDown * q11EdgeS000G031082P03AtanDown) = N3.frac (291795402258286141609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G031082P03AtanDown ^ 2) = (q11EdgeS000G031082P03AtanDown * q11EdgeS000G031082P03AtanDown) := pow_two q11EdgeS000G031082P03AtanDown
  have hBridge8 : (q11EdgeS000G031082P03AtanDown ^ 2) = N3.frac (291795402258286141609) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G031082P03AtanDown ^ 2)) = N3.frac (-291795402258286141609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (291795402258286141609) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G031082P03AtanH4 = N3.frac (3321919845319905655167503) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_aed8b533f394f36a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G031082P03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-291795402258286141609 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-291795402258286141609 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G031082P03AtanDown ^ 2)) * q11EdgeS000G031082P03AtanH5) = N3.frac (-291795402258286141609) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-291795402258286141609 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3321919845319905655167503 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G031082P03AtanDown ^ 2)) * q11EdgeS000G031082P03AtanH5)) = N3.frac (3321919845319905655167503) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3321919845319905655167503 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3321919845319905655167503 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G031082P03AtanDown ^ 2)) * q11EdgeS000G031082P03AtanH5)) = q11EdgeS000G031082P03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G031082P03AtanDown ^ 2) 4 1 q11EdgeS000G031082P03AtanH5 q11EdgeS000G031082P03AtanH4 q11EdgeS000G031082P03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_a5fa147860c22a27 : q11EdgeS000G031082P03AtanH3 = N3.frac (9036256134422217467543463866329752946903772083375) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS000G031082P03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G031082P03AtanH3_exact : hsum (-q11EdgeS000G031082P03AtanDown ^ 2) 3 3 = q11EdgeS000G031082P03AtanH3 := by
  have hBridge1 : q11EdgeS000G031082P03AtanDown = N3.frac (17082019853) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (17082019853 : Int) * (17082019853 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (291795402258286141609 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G031082P03AtanDown * q11EdgeS000G031082P03AtanDown) = N3.frac (291795402258286141609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G031082P03AtanDown ^ 2) = (q11EdgeS000G031082P03AtanDown * q11EdgeS000G031082P03AtanDown) := pow_two q11EdgeS000G031082P03AtanDown
  have hBridge8 : (q11EdgeS000G031082P03AtanDown ^ 2) = N3.frac (291795402258286141609) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G031082P03AtanDown ^ 2)) = N3.frac (-291795402258286141609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (291795402258286141609) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G031082P03AtanH3 = N3.frac (9036256134422217467543463866329752946903772083375) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_a5fa147860c22a27
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G031082P03AtanH4 = N3.frac (3321919845319905655167503) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_aed8b533f394f36a
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-291795402258286141609 : Int) * (3321919845319905655167503 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-969320937534905548833719443178319602472932327 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G031082P03AtanDown ^ 2)) * q11EdgeS000G031082P03AtanH4) = N3.frac (-969320937534905548833719443178319602472932327) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-969320937534905548833719443178319602472932327 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9036256134422217467543463866329752946903772083375 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G031082P03AtanDown ^ 2)) * q11EdgeS000G031082P03AtanH4)) = N3.frac (9036256134422217467543463866329752946903772083375) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9036256134422217467543463866329752946903772083375 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9036256134422217467543463866329752946903772083375 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G031082P03AtanDown ^ 2)) * q11EdgeS000G031082P03AtanH4)) = q11EdgeS000G031082P03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G031082P03AtanDown ^ 2) 3 2 q11EdgeS000G031082P03AtanH4 q11EdgeS000G031082P03AtanH3 q11EdgeS000G031082P03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_160373595c8e3f33 : q11EdgeS000G031082P03AtanH2 = N3.frac (19118457183335179635193024056274085109218255610620717739029652867348396637) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS000G031082P03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G031082P03AtanH2_exact : hsum (-q11EdgeS000G031082P03AtanDown ^ 2) 2 4 = q11EdgeS000G031082P03AtanH2 := by
  have hBridge1 : q11EdgeS000G031082P03AtanDown = N3.frac (17082019853) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (17082019853 : Int) * (17082019853 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (291795402258286141609 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G031082P03AtanDown * q11EdgeS000G031082P03AtanDown) = N3.frac (291795402258286141609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G031082P03AtanDown ^ 2) = (q11EdgeS000G031082P03AtanDown * q11EdgeS000G031082P03AtanDown) := pow_two q11EdgeS000G031082P03AtanDown
  have hBridge8 : (q11EdgeS000G031082P03AtanDown ^ 2) = N3.frac (291795402258286141609) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G031082P03AtanDown ^ 2)) = N3.frac (-291795402258286141609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (291795402258286141609) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G031082P03AtanH2 = N3.frac (19118457183335179635193024056274085109218255610620717739029652867348396637) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_160373595c8e3f33
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G031082P03AtanH3 = N3.frac (9036256134422217467543463866329752946903772083375) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_a5fa147860c22a27
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-291795402258286141609 : Int) * (9036256134422217467543463866329752946903772083375 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-2636737993652636715223838791565888995243692047118758376172856204650375 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G031082P03AtanDown ^ 2)) * q11EdgeS000G031082P03AtanH3) = N3.frac (-2636737993652636715223838791565888995243692047118758376172856204650375) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-2636737993652636715223838791565888995243692047118758376172856204650375 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19118457183335179635193024056274085109218255610620717739029652867348396637 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G031082P03AtanDown ^ 2)) * q11EdgeS000G031082P03AtanH3)) = N3.frac (19118457183335179635193024056274085109218255610620717739029652867348396637) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19118457183335179635193024056274085109218255610620717739029652867348396637 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19118457183335179635193024056274085109218255610620717739029652867348396637 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G031082P03AtanDown ^ 2)) * q11EdgeS000G031082P03AtanH3)) = q11EdgeS000G031082P03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G031082P03AtanDown ^ 2) 2 3 q11EdgeS000G031082P03AtanH3 q11EdgeS000G031082P03AtanH2 q11EdgeS000G031082P03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_05bb2e50ea855e04 : q11EdgeS000G031082P03AtanH1 = N3.frac (9631394081816924426823870463097895868897096487493228197007382698926974794126879432608787696801947) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS000G031082P03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G031082P03AtanH1_exact : hsum (-q11EdgeS000G031082P03AtanDown ^ 2) 1 5 = q11EdgeS000G031082P03AtanH1 := by
  have hBridge1 : q11EdgeS000G031082P03AtanDown = N3.frac (17082019853) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (17082019853 : Int) * (17082019853 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (291795402258286141609 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G031082P03AtanDown * q11EdgeS000G031082P03AtanDown) = N3.frac (291795402258286141609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G031082P03AtanDown ^ 2) = (q11EdgeS000G031082P03AtanDown * q11EdgeS000G031082P03AtanDown) := pow_two q11EdgeS000G031082P03AtanDown
  have hBridge8 : (q11EdgeS000G031082P03AtanDown ^ 2) = N3.frac (291795402258286141609) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G031082P03AtanDown ^ 2)) = N3.frac (-291795402258286141609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (291795402258286141609) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G031082P03AtanH1 = N3.frac (9631394081816924426823870463097895868897096487493228197007382698926974794126879432608787696801947) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_05bb2e50ea855e04
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G031082P03AtanH2 = N3.frac (19118457183335179635193024056274085109218255610620717739029652867348396637) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_160373595c8e3f33
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-291795402258286141609 : Int) * (19118457183335179635193024056274085109218255610620717739029652867348396637 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-5578677904369108981793875284263085658074306733076292402121430114680609297494923940123281368933 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G031082P03AtanDown ^ 2)) * q11EdgeS000G031082P03AtanH2) = N3.frac (-5578677904369108981793875284263085658074306733076292402121430114680609297494923940123281368933) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-5578677904369108981793875284263085658074306733076292402121430114680609297494923940123281368933 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9631394081816924426823870463097895868897096487493228197007382698926974794126879432608787696801947 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G031082P03AtanDown ^ 2)) * q11EdgeS000G031082P03AtanH2)) = N3.frac (9631394081816924426823870463097895868897096487493228197007382698926974794126879432608787696801947) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9631394081816924426823870463097895868897096487493228197007382698926974794126879432608787696801947 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9631394081816924426823870463097895868897096487493228197007382698926974794126879432608787696801947 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G031082P03AtanDown ^ 2)) * q11EdgeS000G031082P03AtanH2)) = q11EdgeS000G031082P03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G031082P03AtanDown ^ 2) 1 4 q11EdgeS000G031082P03AtanH2 q11EdgeS000G031082P03AtanH1 q11EdgeS000G031082P03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_1eeaf954e4026567 : q11EdgeS000G031082P03AtanH0 = N3.frac (8734978497602027864145762991068352739359530837510992687028172428458409217870731795940158242765913851354676124491170603437) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS000G031082P03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G031082P03AtanH0_exact : hsum (-q11EdgeS000G031082P03AtanDown ^ 2) 0 6 = q11EdgeS000G031082P03AtanH0 := by
  have hBridge1 : q11EdgeS000G031082P03AtanDown = N3.frac (17082019853) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (17082019853 : Int) * (17082019853 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (291795402258286141609 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G031082P03AtanDown * q11EdgeS000G031082P03AtanDown) = N3.frac (291795402258286141609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G031082P03AtanDown ^ 2) = (q11EdgeS000G031082P03AtanDown * q11EdgeS000G031082P03AtanDown) := pow_two q11EdgeS000G031082P03AtanDown
  have hBridge8 : (q11EdgeS000G031082P03AtanDown ^ 2) = N3.frac (291795402258286141609) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G031082P03AtanDown ^ 2)) = N3.frac (-291795402258286141609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (291795402258286141609) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G031082P03AtanH0 = N3.frac (8734978497602027864145762991068352739359530837510992687028172428458409217870731795940158242765913851354676124491170603437) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_1eeaf954e4026567
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G031082P03AtanH1 = N3.frac (9631394081816924426823870463097895868897096487493228197007382698926974794126879432608787696801947) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_05bb2e50ea855e04
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-291795402258286141609 : Int) * (9631394081816924426823870463097895868897096487493228197007382698926974794126879432608787696801947 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-2810396510411845969236941539495058054952143107424766056041116867122042176489629247069441917365041150601698639268912723 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G031082P03AtanDown ^ 2)) * q11EdgeS000G031082P03AtanH1) = N3.frac (-2810396510411845969236941539495058054952143107424766056041116867122042176489629247069441917365041150601698639268912723) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-2810396510411845969236941539495058054952143107424766056041116867122042176489629247069441917365041150601698639268912723 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8734978497602027864145762991068352739359530837510992687028172428458409217870731795940158242765913851354676124491170603437 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G031082P03AtanDown ^ 2)) * q11EdgeS000G031082P03AtanH1)) = N3.frac (8734978497602027864145762991068352739359530837510992687028172428458409217870731795940158242765913851354676124491170603437) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8734978497602027864145762991068352739359530837510992687028172428458409217870731795940158242765913851354676124491170603437 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8734978497602027864145762991068352739359530837510992687028172428458409217870731795940158242765913851354676124491170603437 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G031082P03AtanDown ^ 2)) * q11EdgeS000G031082P03AtanH1)) = q11EdgeS000G031082P03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G031082P03AtanDown ^ 2) 0 5 q11EdgeS000G031082P03AtanH1 q11EdgeS000G031082P03AtanH0 q11EdgeS000G031082P03AtanH1_exact hBridge33
theorem q11EdgeS000G031082P03AtanP0_exact : (q11EdgeS000G031082P03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G031082P03AtanP0 := by
  have hBridge1 : q11EdgeS000G031082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G031082P03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_38483918c3768346 : q11EdgeS000G031082P03AtanP1 = N3.frac (291795402258286141609) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS000G031082P03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G031082P03AtanP1_exact : (q11EdgeS000G031082P03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G031082P03AtanP1 := by
  have hBridge1 : q11EdgeS000G031082P03AtanP1 = N3.frac (291795402258286141609) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_38483918c3768346
  have hBridge2 : q11EdgeS000G031082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G031082P03AtanDown = N3.frac (17082019853) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (17082019853 : Int) * (17082019853 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (291795402258286141609 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G031082P03AtanDown * q11EdgeS000G031082P03AtanDown) = N3.frac (291795402258286141609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G031082P03AtanDown ^ 2) = (q11EdgeS000G031082P03AtanDown * q11EdgeS000G031082P03AtanDown) := pow_two q11EdgeS000G031082P03AtanDown
  have hBridge10 : (q11EdgeS000G031082P03AtanDown ^ 2) = N3.frac (291795402258286141609) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (291795402258286141609 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (291795402258286141609 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G031082P03AtanP0 * (q11EdgeS000G031082P03AtanDown ^ 2)) = N3.frac (291795402258286141609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (291795402258286141609 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (291795402258286141609 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G031082P03AtanP0 * (q11EdgeS000G031082P03AtanDown ^ 2)) = q11EdgeS000G031082P03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G031082P03AtanDown ^ 2) 0 q11EdgeS000G031082P03AtanP0 q11EdgeS000G031082P03AtanP1 q11EdgeS000G031082P03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_95b6340ea94416dc : q11EdgeS000G031082P03AtanP2 = N3.frac (85144556779075021110365894583264401108881) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS000G031082P03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G031082P03AtanP2_exact : (q11EdgeS000G031082P03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G031082P03AtanP2 := by
  have hBridge1 : q11EdgeS000G031082P03AtanP2 = N3.frac (85144556779075021110365894583264401108881) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_95b6340ea94416dc
  have hBridge2 : q11EdgeS000G031082P03AtanP1 = N3.frac (291795402258286141609) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_38483918c3768346
  have hBridge3 : q11EdgeS000G031082P03AtanDown = N3.frac (17082019853) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (17082019853 : Int) * (17082019853 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (291795402258286141609 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G031082P03AtanDown * q11EdgeS000G031082P03AtanDown) = N3.frac (291795402258286141609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G031082P03AtanDown ^ 2) = (q11EdgeS000G031082P03AtanDown * q11EdgeS000G031082P03AtanDown) := pow_two q11EdgeS000G031082P03AtanDown
  have hBridge10 : (q11EdgeS000G031082P03AtanDown ^ 2) = N3.frac (291795402258286141609) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (291795402258286141609 : Int) * (291795402258286141609 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (85144556779075021110365894583264401108881 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G031082P03AtanP1 * (q11EdgeS000G031082P03AtanDown ^ 2)) = N3.frac (85144556779075021110365894583264401108881) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (85144556779075021110365894583264401108881 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (85144556779075021110365894583264401108881 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G031082P03AtanP1 * (q11EdgeS000G031082P03AtanDown ^ 2)) = q11EdgeS000G031082P03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G031082P03AtanDown ^ 2) 1 q11EdgeS000G031082P03AtanP1 q11EdgeS000G031082P03AtanP2 q11EdgeS000G031082P03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_7403f7ac5e3241a4 : q11EdgeS000G031082P03AtanP3 = N3.frac (24844790195453680022533414407559888259992172311459014593529529) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS000G031082P03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G031082P03AtanP3_exact : (q11EdgeS000G031082P03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G031082P03AtanP3 := by
  have hBridge1 : q11EdgeS000G031082P03AtanP3 = N3.frac (24844790195453680022533414407559888259992172311459014593529529) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_7403f7ac5e3241a4
  have hBridge2 : q11EdgeS000G031082P03AtanP2 = N3.frac (85144556779075021110365894583264401108881) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_95b6340ea94416dc
  have hBridge3 : q11EdgeS000G031082P03AtanDown = N3.frac (17082019853) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (17082019853 : Int) * (17082019853 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (291795402258286141609 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G031082P03AtanDown * q11EdgeS000G031082P03AtanDown) = N3.frac (291795402258286141609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G031082P03AtanDown ^ 2) = (q11EdgeS000G031082P03AtanDown * q11EdgeS000G031082P03AtanDown) := pow_two q11EdgeS000G031082P03AtanDown
  have hBridge10 : (q11EdgeS000G031082P03AtanDown ^ 2) = N3.frac (291795402258286141609) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (85144556779075021110365894583264401108881 : Int) * (291795402258286141609 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (24844790195453680022533414407559888259992172311459014593529529 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G031082P03AtanP2 * (q11EdgeS000G031082P03AtanDown ^ 2)) = N3.frac (24844790195453680022533414407559888259992172311459014593529529) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (24844790195453680022533414407559888259992172311459014593529529 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (24844790195453680022533414407559888259992172311459014593529529 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G031082P03AtanP2 * (q11EdgeS000G031082P03AtanDown ^ 2)) = q11EdgeS000G031082P03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G031082P03AtanDown ^ 2) 2 q11EdgeS000G031082P03AtanP2 q11EdgeS000G031082P03AtanP3 q11EdgeS000G031082P03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_2b7c9398831546fd : q11EdgeS000G031082P03AtanP4 = N3.frac (7249595549105130133223350701786769218504790575744007196711847410129623502417072161) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS000G031082P03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G031082P03AtanP4_exact : (q11EdgeS000G031082P03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G031082P03AtanP4 := by
  have hBridge1 : q11EdgeS000G031082P03AtanP4 = N3.frac (7249595549105130133223350701786769218504790575744007196711847410129623502417072161) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_2b7c9398831546fd
  have hBridge2 : q11EdgeS000G031082P03AtanP3 = N3.frac (24844790195453680022533414407559888259992172311459014593529529) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_7403f7ac5e3241a4
  have hBridge3 : q11EdgeS000G031082P03AtanDown = N3.frac (17082019853) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (17082019853 : Int) * (17082019853 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (291795402258286141609 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G031082P03AtanDown * q11EdgeS000G031082P03AtanDown) = N3.frac (291795402258286141609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G031082P03AtanDown ^ 2) = (q11EdgeS000G031082P03AtanDown * q11EdgeS000G031082P03AtanDown) := pow_two q11EdgeS000G031082P03AtanDown
  have hBridge10 : (q11EdgeS000G031082P03AtanDown ^ 2) = N3.frac (291795402258286141609) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (24844790195453680022533414407559888259992172311459014593529529 : Int) * (291795402258286141609 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (7249595549105130133223350701786769218504790575744007196711847410129623502417072161 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G031082P03AtanP3 * (q11EdgeS000G031082P03AtanDown ^ 2)) = N3.frac (7249595549105130133223350701786769218504790575744007196711847410129623502417072161) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7249595549105130133223350701786769218504790575744007196711847410129623502417072161 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (7249595549105130133223350701786769218504790575744007196711847410129623502417072161 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G031082P03AtanP3 * (q11EdgeS000G031082P03AtanDown ^ 2)) = q11EdgeS000G031082P03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G031082P03AtanDown ^ 2) 3 q11EdgeS000G031082P03AtanP3 q11EdgeS000G031082P03AtanP4 q11EdgeS000G031082P03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_502cecb8d72603e0 : q11EdgeS000G031082P03AtanP5 = N3.frac (2115398649461012250090364928632951837381998208668364630946931876544463701337177379873154175955217647049) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS000G031082P03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G031082P03AtanP5_exact : (q11EdgeS000G031082P03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G031082P03AtanP5 := by
  have hBridge1 : q11EdgeS000G031082P03AtanP5 = N3.frac (2115398649461012250090364928632951837381998208668364630946931876544463701337177379873154175955217647049) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_502cecb8d72603e0
  have hBridge2 : q11EdgeS000G031082P03AtanP4 = N3.frac (7249595549105130133223350701786769218504790575744007196711847410129623502417072161) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_2b7c9398831546fd
  have hBridge3 : q11EdgeS000G031082P03AtanDown = N3.frac (17082019853) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (17082019853 : Int) * (17082019853 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (291795402258286141609 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G031082P03AtanDown * q11EdgeS000G031082P03AtanDown) = N3.frac (291795402258286141609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G031082P03AtanDown ^ 2) = (q11EdgeS000G031082P03AtanDown * q11EdgeS000G031082P03AtanDown) := pow_two q11EdgeS000G031082P03AtanDown
  have hBridge10 : (q11EdgeS000G031082P03AtanDown ^ 2) = N3.frac (291795402258286141609) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7249595549105130133223350701786769218504790575744007196711847410129623502417072161 : Int) * (291795402258286141609 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (2115398649461012250090364928632951837381998208668364630946931876544463701337177379873154175955217647049 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G031082P03AtanP4 * (q11EdgeS000G031082P03AtanDown ^ 2)) = N3.frac (2115398649461012250090364928632951837381998208668364630946931876544463701337177379873154175955217647049) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2115398649461012250090364928632951837381998208668364630946931876544463701337177379873154175955217647049 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (2115398649461012250090364928632951837381998208668364630946931876544463701337177379873154175955217647049 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G031082P03AtanP4 * (q11EdgeS000G031082P03AtanDown ^ 2)) = q11EdgeS000G031082P03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G031082P03AtanDown ^ 2) 4 q11EdgeS000G031082P03AtanP4 q11EdgeS000G031082P03AtanP5 q11EdgeS000G031082P03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_f51af7ad7072668c : q11EdgeS000G031082P03AtanP6 = N3.frac (617263599856111307976216932228477210838896571915388871321243185970112427035329068253928211175100553266416116726113794961841) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS000G031082P03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G031082P03AtanP6_exact : (q11EdgeS000G031082P03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G031082P03AtanP6 := by
  have hBridge1 : q11EdgeS000G031082P03AtanP6 = N3.frac (617263599856111307976216932228477210838896571915388871321243185970112427035329068253928211175100553266416116726113794961841) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_f51af7ad7072668c
  have hBridge2 : q11EdgeS000G031082P03AtanP5 = N3.frac (2115398649461012250090364928632951837381998208668364630946931876544463701337177379873154175955217647049) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_502cecb8d72603e0
  have hBridge3 : q11EdgeS000G031082P03AtanDown = N3.frac (17082019853) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (17082019853 : Int) * (17082019853 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (291795402258286141609 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G031082P03AtanDown * q11EdgeS000G031082P03AtanDown) = N3.frac (291795402258286141609) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G031082P03AtanDown ^ 2) = (q11EdgeS000G031082P03AtanDown * q11EdgeS000G031082P03AtanDown) := pow_two q11EdgeS000G031082P03AtanDown
  have hBridge10 : (q11EdgeS000G031082P03AtanDown ^ 2) = N3.frac (291795402258286141609) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2115398649461012250090364928632951837381998208668364630946931876544463701337177379873154175955217647049 : Int) * (291795402258286141609 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (617263599856111307976216932228477210838896571915388871321243185970112427035329068253928211175100553266416116726113794961841 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G031082P03AtanP5 * (q11EdgeS000G031082P03AtanDown ^ 2)) = N3.frac (617263599856111307976216932228477210838896571915388871321243185970112427035329068253928211175100553266416116726113794961841) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (617263599856111307976216932228477210838896571915388871321243185970112427035329068253928211175100553266416116726113794961841 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (617263599856111307976216932228477210838896571915388871321243185970112427035329068253928211175100553266416116726113794961841 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G031082P03AtanP5 * (q11EdgeS000G031082P03AtanDown ^ 2)) = q11EdgeS000G031082P03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G031082P03AtanDown ^ 2) 5 q11EdgeS000G031082P03AtanP5 q11EdgeS000G031082P03AtanP6 q11EdgeS000G031082P03AtanP5_exact hBridge19
def q11EdgeS000G031082P03AtanSeries : QI := ⟨((586251648072205977875562014997744514889096074078885202973650187429143383820106557275098029140366126021729075434522873023248324954737125477198138379579720347 : Rat) / (45045 * 2 ^ 507)), ((586251648089371403174338729659968589342428815688128024042399815720826812124121511042125040276941506504758763158818872896211508854998492335444920276681456997 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS000G031082P03AtanShifted : QI := ⟨((586251648072205977875562014997744514889096074078885202973650187429143383820106557275098029140366126021729075434522873023248324954737125477198138379579720347 : Rat) / (45045 * 2 ^ 507)), ((586251648089371403174338729659968589342428815688128024042399815720826812124121511042125040276941506504758763158818872896211508854998492335444920276681456997 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS000G031082P03AtanPositive : QI := ⟨((554281344687272351592847082405237988195938972208876380349234801529314482597967083059251605468347822254146338922852193602540624369305774493897398144835389547475065179007471 : Rat) / (859165191650390625 * 2 ^ 507)), ((554281344687599756099399676357782016844230922143666921263926206987929780573642110219125507467370620073109361241919977447271662766897135933284858936282299594419793981806097 : Rat) / (859165191650390625 * 2 ^ 507))⟩
def q11EdgeS000G031082P03AtanValue : QI := ⟨((423238943723 : Rat) / 274877906944), ((846477887447 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_a958dc893d8ca518 : q11EdgeS000G031082P03AtanSeries.lo = N3.frac (586251648072205977875562014997744514889096074078885202973650187429143383820106557275098029140366126021729075434522873023248324954737125477198138379579720347) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G031082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e7f0c0a470ba1c85 : q11EdgeS000G031082P03AtanSeries.hi = N3.frac (586251648089371403174338729659968589342428815688128024042399815720826812124121511042125040276941506504758763158818872896211508854998492335444920276681456997) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G031082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G031082P03AtanSeries_exact : atser q11EdgeS000G031082P03AtanRatio = q11EdgeS000G031082P03AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G031082P03AtanRatio q11EdgeS000G031082P03AtanDown q11EdgeS000G031082P03AtanUp q11EdgeS000G031082P03AtanH0 q11EdgeS000G031082P03AtanP6 q11EdgeS000G031082P03AtanSeries
    q11EdgeS000G031082P03AtanDown_exact q11EdgeS000G031082P03AtanUp_exact q11EdgeS000G031082P03AtanH0_exact q11EdgeS000G031082P03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G031082P03AtanDown = N3.frac (17082019853) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G031082P03AtanUp = N3.frac (34164039707) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G031082P03AtanH0 = N3.frac (8734978497602027864145762991068352739359530837510992687028172428458409217870731795940158242765913851354676124491170603437) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_1eeaf954e4026567
  have hBridge7 : q11EdgeS000G031082P03AtanP6 = N3.frac (617263599856111307976216932228477210838896571915388871321243185970112427035329068253928211175100553266416116726113794961841) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_f51af7ad7072668c
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (17082019853 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17082019853 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G031082P03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (17082019853 : Int) * (8734978497602027864145762991068352739359530837510992687028172428458409217870731795940158242765913851354676124491170603437 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (149211076111565952868397110299262263173746440271128494185553056993233768444466042925888127902888934040528268502943275771120824034761 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G031082P03AtanDown * q11EdgeS000G031082P03AtanH0) = N3.frac (149211076111565952868397110299262263173746440271128494185553056993233768444466042925888127902888934040528268502943275771120824034761) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (17082019853 : Int) * (617263599856111307976216932228477210838896571915388871321243185970112427035329068253928211175100553266416116726113794961841 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (10544109067276341306227534888161603247508098026072314936124738443382431543259505076301593748529844110168204104074641209075339339429373 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G031082P03AtanDown * q11EdgeS000G031082P03AtanP6) = N3.frac (10544109067276341306227534888161603247508098026072314936124738443382431543259505076301593748529844110168204104074641209075339339429373) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (10544109067276341306227534888161603247508098026072314936124738443382431543259505076301593748529844110168204104074641209075339339429373 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (10544109067276341306227534888161603247508098026072314936124738443382431543259505076301593748529844110168204104074641209075339339429373 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G031082P03AtanDown * q11EdgeS000G031082P03AtanP6) / (13 : Rat)) = N3.frac (10544109067276341306227534888161603247508098026072314936124738443382431543259505076301593748529844110168204104074641209075339339429373) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((149211076111565952868397110299262263173746440271128494185553056993233768444466042925888127902888934040528268502943275771120824034761 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (10544109067276341306227534888161603247508098026072314936124738443382431543259505076301593748529844110168204104074641209075339339429373 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (586251648072205977875562014997744514889096074078885202973650187429143383820106557275098029140366126021729075434522873023248324954737125477198138379579720347 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G031082P03AtanDown * q11EdgeS000G031082P03AtanH0) - ((q11EdgeS000G031082P03AtanDown * q11EdgeS000G031082P03AtanP6) / (13 : Rat))) = N3.frac (586251648072205977875562014997744514889096074078885202973650187429143383820106557275098029140366126021729075434522873023248324954737125477198138379579720347) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((149211076111565952868397110299262263173746440271128494185553056993233768444466042925888127902888934040528268502943275771120824034761 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (10544109067276341306227534888161603247508098026072314936124738443382431543259505076301593748529844110168204104074641209075339339429373 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (586251648072205977948632690833969560141252890853845113478881306749824526327450994687738279735154496200499120111834692706713979395974389056090240001825275237 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G031082P03AtanDown * q11EdgeS000G031082P03AtanH0) + ((q11EdgeS000G031082P03AtanDown * q11EdgeS000G031082P03AtanP6) / (13 : Rat))) = N3.frac (586251648072205977948632690833969560141252890853845113478881306749824526327450994687738279735154496200499120111834692706713979395974389056090240001825275237) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((34164039707 : Int) * 549755813888 - (17082019853 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS000G031082P03AtanUp - q11EdgeS000G031082P03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((586251648072205977948632690833969560141252890853845113478881306749824526327450994687738279735154496200499120111834692706713979395974389056090240001825275237 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (586251648089371403174338729659968589342428815688128024042399815720826812124121511042125040276941506504758763158818872896211508854998492335444920276681456997 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G031082P03AtanDown * q11EdgeS000G031082P03AtanH0) + ((q11EdgeS000G031082P03AtanDown * q11EdgeS000G031082P03AtanP6) / (13 : Rat))) + (q11EdgeS000G031082P03AtanUp - q11EdgeS000G031082P03AtanDown)) = N3.frac (586251648089371403174338729659968589342428815688128024042399815720826812124121511042125040276941506504758763158818872896211508854998492335444920276681456997) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G031082P03AtanSeries.lo = N3.frac (586251648072205977875562014997744514889096074078885202973650187429143383820106557275098029140366126021729075434522873023248324954737125477198138379579720347) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a958dc893d8ca518
  have hBridge52 : q11EdgeS000G031082P03AtanSeries.hi = N3.frac (586251648089371403174338729659968589342428815688128024042399815720826812124121511042125040276941506504758763158818872896211508854998492335444920276681456997) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e7f0c0a470ba1c85
  have hInt53 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (586251648072205977875562014997744514889096074078885202973650187429143383820106557275098029140366126021729075434522873023248324954737125477198138379579720347 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (586251648072205977875562014997744514889096074078885202973650187429143383820106557275098029140366126021729075434522873023248324954737125477198138379579720347 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G031082P03AtanDown * q11EdgeS000G031082P03AtanH0) - ((q11EdgeS000G031082P03AtanDown * q11EdgeS000G031082P03AtanP6) / (13 : Rat))) = q11EdgeS000G031082P03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (586251648089371403174338729659968589342428815688128024042399815720826812124121511042125040276941506504758763158818872896211508854998492335444920276681456997 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (586251648089371403174338729659968589342428815688128024042399815720826812124121511042125040276941506504758763158818872896211508854998492335444920276681456997 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G031082P03AtanDown * q11EdgeS000G031082P03AtanH0) + ((q11EdgeS000G031082P03AtanDown * q11EdgeS000G031082P03AtanP6) / (13 : Rat))) + (q11EdgeS000G031082P03AtanUp - q11EdgeS000G031082P03AtanDown)) = q11EdgeS000G031082P03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_c2deedf615454f0f : q11EdgeS000G031082P03AtanShifted.lo = N3.frac (586251648072205977875562014997744514889096074078885202973650187429143383820106557275098029140366126021729075434522873023248324954737125477198138379579720347) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G031082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9c56aa34cb98b39a : q11EdgeS000G031082P03AtanShifted.hi = N3.frac (586251648089371403174338729659968589342428815688128024042399815720826812124121511042125040276941506504758763158818872896211508854998492335444920276681456997) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G031082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G031082P03AtanShifted_exact : atanS q11EdgeS000G031082P03AtanReduced = q11EdgeS000G031082P03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G031082P03AtanReduced q11EdgeS000G031082P03AtanRatio q11EdgeS000G031082P03AtanIndex q11EdgeS000G031082P03AtanSeries q11EdgeS000G031082P03AtanShifted
    q11EdgeS000G031082P03AtanIndex_exact q11EdgeS000G031082P03AtanRatio_exact q11EdgeS000G031082P03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G031082P03AtanSeries.lo = N3.frac (586251648072205977875562014997744514889096074078885202973650187429143383820106557275098029140366126021729075434522873023248324954737125477198138379579720347) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a958dc893d8ca518
  have hBridge5 : q11EdgeS000G031082P03AtanSeries.hi = N3.frac (586251648089371403174338729659968589342428815688128024042399815720826812124121511042125040276941506504758763158818872896211508854998492335444920276681456997) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e7f0c0a470ba1c85
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (586251648072205977875562014997744514889096074078885202973650187429143383820106557275098029140366126021729075434522873023248324954737125477198138379579720347 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (586251648072205977875562014997744514889096074078885202973650187429143383820106557275098029140366126021729075434522873023248324954737125477198138379579720347 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G031082P03AtanSeries.lo) = N3.frac (586251648072205977875562014997744514889096074078885202973650187429143383820106557275098029140366126021729075434522873023248324954737125477198138379579720347) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (586251648089371403174338729659968589342428815688128024042399815720826812124121511042125040276941506504758763158818872896211508854998492335444920276681456997 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (586251648089371403174338729659968589342428815688128024042399815720826812124121511042125040276941506504758763158818872896211508854998492335444920276681456997 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G031082P03AtanSeries.hi) = N3.frac (586251648089371403174338729659968589342428815688128024042399815720826812124121511042125040276941506504758763158818872896211508854998492335444920276681456997) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G031082P03AtanShifted.lo = N3.frac (586251648072205977875562014997744514889096074078885202973650187429143383820106557275098029140366126021729075434522873023248324954737125477198138379579720347) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c2deedf615454f0f
  have hBridge17 : q11EdgeS000G031082P03AtanShifted.hi = N3.frac (586251648089371403174338729659968589342428815688128024042399815720826812124121511042125040276941506504758763158818872896211508854998492335444920276681456997) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9c56aa34cb98b39a
  have hInt18 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (586251648072205977875562014997744514889096074078885202973650187429143383820106557275098029140366126021729075434522873023248324954737125477198138379579720347 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (586251648072205977875562014997744514889096074078885202973650187429143383820106557275098029140366126021729075434522873023248324954737125477198138379579720347 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G031082P03AtanSeries.lo) = q11EdgeS000G031082P03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (586251648089371403174338729659968589342428815688128024042399815720826812124121511042125040276941506504758763158818872896211508854998492335444920276681456997 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (586251648089371403174338729659968589342428815688128024042399815720826812124121511042125040276941506504758763158818872896211508854998492335444920276681456997 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G031082P03AtanSeries.hi) = q11EdgeS000G031082P03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G031082P03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_576fc8b6aed3615d : q11EdgeS000G031082P03AtanPositive.lo = N3.frac (554281344687272351592847082405237988195938972208876380349234801529314482597967083059251605468347822254146338922852193602540624369305774493897398144835389547475065179007471) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G031082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b249a5e975de8fa4 : q11EdgeS000G031082P03AtanPositive.hi = N3.frac (554281344687599756099399676357782016844230922143666921263926206987929780573642110219125507467370620073109361241919977447271662766897135933284858936282299594419793981806097) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G031082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G031082P03AtanPositive_exact : atanP q11EdgeS000G031082P03AtanMagnitude = q11EdgeS000G031082P03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G031082P03AtanMagnitude q11EdgeS000G031082P03AtanReduced q11EdgeS000G031082P03AtanShifted q11EdgeS000G031082P03AtanPositive
    q11EdgeS000G031082P03AtanReduced_exact q11EdgeS000G031082P03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G031082P03AtanMagnitude = N3.frac (2226184159868973885231) (69172023387500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (69172023387500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 69172023387499999999 rfl
  have hInt7 : (1 : Int) * 69172023387500000000 < (2226184159868973885231 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2157012136481473885230 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G031082P03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G031082P03AtanShifted.lo = N3.frac (586251648072205977875562014997744514889096074078885202973650187429143383820106557275098029140366126021729075434522873023248324954737125477198138379579720347) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c2deedf615454f0f
  have hBridge24 : q11EdgeS000G031082P03AtanShifted.hi = N3.frac (586251648089371403174338729659968589342428815688128024042399815720826812124121511042125040276941506504758763158818872896211508854998492335444920276681456997) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9c56aa34cb98b39a
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (586251648089371403174338729659968589342428815688128024042399815720826812124121511042125040276941506504758763158818872896211508854998492335444920276681456997 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (554281344687272351592847082405237988195938972208876380349234801529314482597967083059251605468347822254146338922852193602540624369305774493897398144835389547475065179007471 : Int) * 100000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G031082P03AtanShifted.hi) = N3.frac (554281344687272351592847082405237988195938972208876380349234801529314482597967083059251605468347822254146338922852193602540624369305774493897398144835389547475065179007471) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (586251648072205977875562014997744514889096074078885202973650187429143383820106557275098029140366126021729075434522873023248324954737125477198138379579720347 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (554281344687599756099399676357782016844230922143666921263926206987929780573642110219125507467370620073109361241919977447271662766897135933284858936282299594419793981806097 : Int) * 200000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G031082P03AtanShifted.lo) = N3.frac (554281344687599756099399676357782016844230922143666921263926206987929780573642110219125507467370620073109361241919977447271662766897135933284858936282299594419793981806097) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G031082P03AtanPositive.lo = N3.frac (554281344687272351592847082405237988195938972208876380349234801529314482597967083059251605468347822254146338922852193602540624369305774493897398144835389547475065179007471) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_576fc8b6aed3615d
  have hBridge46 : q11EdgeS000G031082P03AtanPositive.hi = N3.frac (554281344687599756099399676357782016844230922143666921263926206987929780573642110219125507467370620073109361241919977447271662766897135933284858936282299594419793981806097) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b249a5e975de8fa4
  have hInt47 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (554281344687272351592847082405237988195938972208876380349234801529314482597967083059251605468347822254146338922852193602540624369305774493897398144835389547475065179007471 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (554281344687272351592847082405237988195938972208876380349234801529314482597967083059251605468347822254146338922852193602540624369305774493897398144835389547475065179007471 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G031082P03AtanShifted.hi) = q11EdgeS000G031082P03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (554281344687599756099399676357782016844230922143666921263926206987929780573642110219125507467370620073109361241919977447271662766897135933284858936282299594419793981806097 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (554281344687599756099399676357782016844230922143666921263926206987929780573642110219125507467370620073109361241919977447271662766897135933284858936282299594419793981806097 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G031082P03AtanShifted.lo) = q11EdgeS000G031082P03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G031082P03AtanValue_exact : atanI q11EdgeS000G031082P03AtanArgument = q11EdgeS000G031082P03AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G031082P03AtanArgument q11EdgeS000G031082P03AtanMagnitude q11EdgeS000G031082P03AtanPositive q11EdgeS000G031082P03AtanValue
    q11EdgeS000G031082P03AtanMagnitude_exact q11EdgeS000G031082P03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G031082P03AtanArgument = N3.frac (2226184159868973885231) (69172023387500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (69172023387500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 69172023387499999999 rfl
  have hInt7 : (0 : Int) * 69172023387500000000 ≤ (2226184159868973885231 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2226184159868973885231 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G031082P03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G031082P03AtanPositive.lo = N3.frac (554281344687272351592847082405237988195938972208876380349234801529314482597967083059251605468347822254146338922852193602540624369305774493897398144835389547475065179007471) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_576fc8b6aed3615d
  have hBridge10 : q11EdgeS000G031082P03AtanPositive.hi = N3.frac (554281344687599756099399676357782016844230922143666921263926206987929780573642110219125507467370620073109361241919977447271662766897135933284858936282299594419793981806097) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b249a5e975de8fa4
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1692955774892 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) ≤ (554281344687272351592847082405237988195938972208876380349234801529314482597967083059251605468347822254146338922852193602540624369305774493897398144835389547475065179007471 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 88367876654480525963408967500009747096602758429189154842472913446099281462433870481543563633278850009141399301831944372066700169695408920970953210686545742201263275114496 rfl
  have hInt13 : (554281344687272351592847082405237988195938972208876380349234801529314482597967083059251605468347822254146338922852193602540624369305774493897398144835389547475065179007471 : Int) * 1099511627776 < ((1692955774892 : Int)+1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 271617181774918181396806193373035184084057986111850526413080943184492385673915165955753558702708339343548275225819284628446462235356855556780959692788654257798736724885503 rfl
  have hBridge14 : (rdn q11EdgeS000G031082P03AtanPositive.lo) = N3.frac (1692955774892) 1099511627776 := root129_rdn_cert (1692955774892 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1692955774894 : Int)-1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) < (554281344687599756099399676357782016844230922143666921263926206987929780573642110219125507467370620073109361241919977447271662766897135933284858936282299594419793981806097 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 88367880165922453520052442019223690794586708608024642106237137025234379272049011890503232559066891047289182775320384817990031661508519610388364308858687210190240871350271 rfl
  have hInt17 : (554281344687599756099399676357782016844230922143666921263926206987929780573642110219125507467370620073109361241919977447271662766897135933284858936282299594419793981806097 : Int) * 1099511627776 ≤ (1692955774894 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 271617178263476253840162718853821240386074035933015039149316719605357287864300024546793889776920298305400491752330844182523130743543744867363548594616512789809759128649728 rfl
  have hBridge18 : (rup q11EdgeS000G031082P03AtanPositive.hi) = N3.frac (1692955774894) 1099511627776 := root129_rup_cert (1692955774894 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G031082P03AtanValue.lo = N3.frac (423238943723) (274877906944) := rfl
  have hBridge20 : q11EdgeS000G031082P03AtanValue.hi = N3.frac (846477887447) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1692955774892 : Int) * 274877906944 = (423238943723 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G031082P03AtanPositive.lo) = q11EdgeS000G031082P03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1692955774894 : Int) * 549755813888 = (846477887447 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G031082P03AtanPositive.hi) = q11EdgeS000G031082P03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G031082P03 : EV := ⟨⟨((-45881724449 : Rat) / 68719476736), ((-734107591179 : Rat) / 1099511627776)⟩, ⟨((1268933526471 : Rat) / 2199023255552), ((317233381619 : Rat) / 549755813888)⟩, ⟨((423238943723 : Rat) / 274877906944), ((846477887447 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS000G031082P03AtU_exact : edge q11EdgeS000G031082P03U q11EdgeS000G031082Y = q11EdgeS000G031082P03 := by
  refine q11Edge082_exact q11EdgeS000G031082P03U q11EdgeS000G031082Y q11EdgeS000G031082P03LogArgument q11EdgeS000G031082P03AtanArgument q11EdgeS000G031082P03LogValue q11EdgeS000G031082P03AtanValue q11EdgeS000G031082P03
    q11EdgeS000G031082P03LogArgument_exact q11EdgeS000G031082P03AtanArgument_exact q11EdgeS000G031082P03LogValue_exact q11EdgeS000G031082P03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G031082P03U = N3.frac (2226184159868973885231) (1250729927929600251250) := rfl
  have hBridge5 : q11EdgeS000G031082Y = N3.frac (55337618710000000) (1000583942343680201) := rfl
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
  have hInt17 : 0 < (1250729927929600251250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1250729927929600251249 rfl
  have hInt18 : (0 : Int) * 1250729927929600251250 ≤ (2226184159868973885231 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2226184159868973885231 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G031082P03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1000583942343680201 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1000583942343680200 rfl
  have hInt22 : (0 : Int) * 1000583942343680201 ≤ (55337618710000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 55337618710000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G031082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G031082P03LogValue.lo = N3.frac (1268933526471) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G031082P03LogValue.hi = N3.frac (317233381619) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1268933526471 : Int) * (2199023255552 : Int) = (1268933526471 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G031082P03LogValue.lo) = N3.frac (1268933526471) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (317233381619 : Int) * (549755813888 : Int) = (317233381619 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G031082P03LogValue.hi) = N3.frac (317233381619) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G031082P03AtanValue.lo = N3.frac (423238943723) (274877906944) := rfl
  have hBridge37 : q11EdgeS000G031082P03AtanValue.hi = N3.frac (846477887447) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1268933526471 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-930089729081 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G031082P03LogValue.lo) - (1 : Rat)) = N3.frac (-930089729081) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1250729927929600251250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2750384197932067875569732157440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (2226184159868973885231 : Int) * (-930089729081 : Int) * (2750384197932067875569732157440000 : Int) = (-2070551022136947513371964777102711 : Int) * 1250729927929600251250 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G031082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G031082P03LogValue.lo) - (1 : Rat))) = N3.frac (-2070551022136947513371964777102711) (2750384197932067875569732157440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1000583942343680201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2148737654634428027788853248 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (55337618710000000 : Int) * (423238943723 : Int) * (2148737654634428027788853248 : Int) = (182976838210675952010390625 : Int) * 1000583942343680201 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS000G031082Y * q11EdgeS000G031082P03AtanValue.lo) = N3.frac (182976838210675952010390625) (2148737654634428027788853248) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2750384197932067875569732157440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2148737654634428027788853248 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2750384197932067875569732157440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-2070551022136947513371964777102711 : Int) * 2148737654634428027788853248 + (182976838210675952010390625 : Int) * 2750384197932067875569732157440000) * (2750384197932067875569732157440000 : Int) = (-1836340669227282294798664777102711 : Int) * 2750384197932067875569732157440000 * 2148737654634428027788853248 := rfl
  have hBridge57 : ((q11EdgeS000G031082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G031082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS000G031082Y * q11EdgeS000G031082P03AtanValue.lo)) = N3.frac (-1836340669227282294798664777102711) (2750384197932067875569732157440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((317233381619 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-232522432269 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G031082P03LogValue.hi) - (1 : Rat)) = N3.frac (-232522432269) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1250729927929600251250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (687596049483016968892433039360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (2226184159868973885231 : Int) * (-232522432269 : Int) * (687596049483016968892433039360000 : Int) = (-517637755531454148143154976919139 : Int) * 1250729927929600251250 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS000G031082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G031082P03LogValue.hi) - (1 : Rat))) = N3.frac (-517637755531454148143154976919139) (687596049483016968892433039360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1000583942343680201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4297475309268856055577706496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (55337618710000000 : Int) * (846477887447 : Int) * (4297475309268856055577706496 : Int) = (365953676421784229166953125 : Int) * 1000583942343680201 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS000G031082Y * q11EdgeS000G031082P03AtanValue.hi) = N3.frac (365953676421784229166953125) (4297475309268856055577706496) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (687596049483016968892433039360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4297475309268856055577706496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (687596049483016968892433039360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-517637755531454148143154976919139 : Int) * 4297475309268856055577706496 + (365953676421784229166953125 : Int) * 687596049483016968892433039360000) * (687596049483016968892433039360000 : Int) = (-459085167303968671476442476919139 : Int) * 687596049483016968892433039360000 * 4297475309268856055577706496 := rfl
  have hBridge77 : ((q11EdgeS000G031082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G031082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS000G031082Y * q11EdgeS000G031082P03AtanValue.hi)) = N3.frac (-459085167303968671476442476919139) (687596049483016968892433039360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2750384197932067875569732157440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-734107591184 : Int) * 2750384197932067875569732157440000 ≤ (-1836340669227282294798664777102711 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1089874139739708454783859256459264 rfl
  have hInt80 : (-1836340669227282294798664777102711 : Int) * 1099511627776 < ((-734107591184 : Int)+1) * 2750384197932067875569732157440000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1660510058192359420785872900980735 rfl
  have hBridge81 : (rdn ((q11EdgeS000G031082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G031082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS000G031082Y * q11EdgeS000G031082P03AtanValue.lo))) = N3.frac (-734107591184) 1099511627776 := root129_rdn_cert (-734107591184 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (687596049483016968892433039360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-734107591179 : Int)-1) * 687596049483016968892433039360000 < (-459085167303968671476442476919139 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 657783992717562019023897426395135 rfl
  have hInt84 : (-459085167303968671476442476919139 : Int) * 1099511627776 ≤ (-734107591179 : Int) * 687596049483016968892433039360000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29812056765454949868535612964864 rfl
  have hBridge85 : (rup ((q11EdgeS000G031082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G031082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS000G031082Y * q11EdgeS000G031082P03AtanValue.hi))) = N3.frac (-734107591179) 1099511627776 := root129_rup_cert (-734107591179 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G031082P03.g.lo = N3.frac (-45881724449) (68719476736) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-734107591184 : Int) * 68719476736 = (-45881724449 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G031082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G031082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS000G031082Y * q11EdgeS000G031082P03AtanValue.lo))) = q11EdgeS000G031082P03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G031082P03.g.hi = N3.frac (-734107591179) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-734107591179 : Int) * 1099511627776 = (-734107591179 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G031082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G031082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS000G031082Y * q11EdgeS000G031082P03AtanValue.hi))) = q11EdgeS000G031082P03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G031082P03.l.lo = N3.frac (1268933526471) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1268933526471 : Int) * 2199023255552 = (1268933526471 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G031082P03LogValue.lo) = q11EdgeS000G031082P03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G031082P03.l.hi = N3.frac (317233381619) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (317233381619 : Int) * 549755813888 = (317233381619 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G031082P03LogValue.hi) = q11EdgeS000G031082P03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G031082P03.a.lo = N3.frac (423238943723) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (423238943723 : Int) * 274877906944 = (423238943723 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS000G031082P03AtanValue.lo = q11EdgeS000G031082P03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G031082P03.a.hi = N3.frac (846477887447) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (846477887447 : Int) * 549755813888 = (846477887447 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS000G031082P03AtanValue.hi = q11EdgeS000G031082P03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G031082P03_exact : edge (q11EdgeS000G031082X - pinnedEdge 3) q11EdgeS000G031082Y = q11EdgeS000G031082P03 := by
  rw [q11EdgeS000G031082P03U_exact]
  exact q11EdgeS000G031082P03AtU_exact

end Li2Lean.P0.Q11Data
end
