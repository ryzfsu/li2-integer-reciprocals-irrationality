/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G014.Coordinates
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
def q11EdgeS001G014082P06U : Rat := ((17554848590026922961 : Rat) / 12521866988326445000)
def q11EdgeS001G014082P06LogArgument : Rat := ((309606117437304122914149674825829007521 : Rat) / 156797152873339593881901886338025000000)
def q11EdgeS001G014082P06AtanArgument : Rat := ((5851616196675640987 : Rat) / 399083452500000000)
theorem q11EdgeS001G014082P06U_exact : q11EdgeS001G014082X - pinnedEdge 6 = q11EdgeS001G014082P06U := by
  have hBridge1 : q11EdgeS001G014082X = N3.frac (30076715578353367961) (12521866988326445000) := rfl
  have hBridge2 : pinnedEdge 6 = N3.frac (32) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (12521866988326445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12521866988326445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((30076715578353367961 : Int) * 32 - (32 : Int) * 12521866988326445000) * (12521866988326445000 : Int) = (17554848590026922961 : Int) * 12521866988326445000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G014082X - pinnedEdge 6) = N3.frac (17554848590026922961) (12521866988326445000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G014082P06U = N3.frac (17554848590026922961) (12521866988326445000) := rfl
  have hInt9 : (12521866988326445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (12521866988326445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (17554848590026922961 : Int) * 12521866988326445000 = (17554848590026922961 : Int) * 12521866988326445000 := rfl
  have hBridge12 : (q11EdgeS001G014082X - pinnedEdge 6) = q11EdgeS001G014082P06U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G014082P06LogArgument_exact : q11EdgeS001G014082P06U ^ 2 + q11EdgeS001G014082Y ^ 2 = q11EdgeS001G014082P06LogArgument := by
  have hBridge1 : q11EdgeS001G014082P06U = N3.frac (17554848590026922961) (12521866988326445000) := rfl
  have hInt2 : (12521866988326445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (12521866988326445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (156797152873339593881901886338025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (17554848590026922961 : Int) * (17554848590026922961 : Int) * (156797152873339593881901886338025000000 : Int) = (308172709018770245107899674825829007521 : Int) * 12521866988326445000 * 12521866988326445000 := rfl
  have hBridge6 : (q11EdgeS001G014082P06U * q11EdgeS001G014082P06U) = N3.frac (308172709018770245107899674825829007521) (156797152873339593881901886338025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G014082P06U ^ 2) = (q11EdgeS001G014082P06U * q11EdgeS001G014082P06U) := pow_two q11EdgeS001G014082P06U
  have hBridge8 : (q11EdgeS001G014082P06U ^ 2) = N3.frac (308172709018770245107899674825829007521) (156797152873339593881901886338025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G014082Y = N3.frac (239450071500000) (2504373397665289) := rfl
  have hInt10 : (2504373397665289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2504373397665289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6271886114933583755276075453521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (239450071500000 : Int) * (239450071500000 : Int) * (6271886114933583755276075453521 : Int) = (57336336741355112250000000000 : Int) * 2504373397665289 * 2504373397665289 := rfl
  have hBridge14 : (q11EdgeS001G014082Y * q11EdgeS001G014082Y) = N3.frac (57336336741355112250000000000) (6271886114933583755276075453521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G014082Y ^ 2) = (q11EdgeS001G014082Y * q11EdgeS001G014082Y) := pow_two q11EdgeS001G014082Y
  have hBridge16 : (q11EdgeS001G014082Y ^ 2) = N3.frac (57336336741355112250000000000) (6271886114933583755276075453521) := hBridge15.trans hBridge14
  have hInt17 : (156797152873339593881901886338025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6271886114933583755276075453521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (156797152873339593881901886338025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((308172709018770245107899674825829007521 : Int) * 6271886114933583755276075453521 + (57336336741355112250000000000 : Int) * 156797152873339593881901886338025000000) * (156797152873339593881901886338025000000 : Int) = (309606117437304122914149674825829007521 : Int) * 156797152873339593881901886338025000000 * 6271886114933583755276075453521 := rfl
  have hBridge21 : ((q11EdgeS001G014082P06U ^ 2) + (q11EdgeS001G014082Y ^ 2)) = N3.frac (309606117437304122914149674825829007521) (156797152873339593881901886338025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G014082P06LogArgument = N3.frac (309606117437304122914149674825829007521) (156797152873339593881901886338025000000) := rfl
  have hInt23 : (156797152873339593881901886338025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (156797152873339593881901886338025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (309606117437304122914149674825829007521 : Int) * 156797152873339593881901886338025000000 = (309606117437304122914149674825829007521 : Int) * 156797152873339593881901886338025000000 := rfl
  have hBridge26 : ((q11EdgeS001G014082P06U ^ 2) + (q11EdgeS001G014082Y ^ 2)) = q11EdgeS001G014082P06LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G014082P06AtanArgument_exact : q11EdgeS001G014082P06U / q11EdgeS001G014082Y = q11EdgeS001G014082P06AtanArgument := by
  have hBridge1 : q11EdgeS001G014082P06U = N3.frac (17554848590026922961) (12521866988326445000) := rfl
  have hBridge2 : q11EdgeS001G014082Y = N3.frac (239450071500000) (2504373397665289) := rfl
  have hInt3 : (12521866988326445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2504373397665289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (399083452500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (239450071500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (17554848590026922961 : Int) * 2504373397665289 * (399083452500000000 : Int) = (5851616196675640987 : Int) * 12521866988326445000 * (239450071500000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G014082P06U / q11EdgeS001G014082Y) = N3.frac (5851616196675640987) (399083452500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G014082P06AtanArgument = N3.frac (5851616196675640987) (399083452500000000) := rfl
  have hInt10 : (399083452500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (399083452500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5851616196675640987 : Int) * 399083452500000000 = (5851616196675640987 : Int) * 399083452500000000 := rfl
  have hBridge13 : (q11EdgeS001G014082P06U / q11EdgeS001G014082Y) = q11EdgeS001G014082P06AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G014082P06LogK : Int := 1
def q11EdgeS001G014082P06LogDown : Rat := ((1085528403783 : Rat) / 1099511627776)
def q11EdgeS001G014082P06LogUp : Rat := ((135691050473 : Rat) / 137438953472)
def q11EdgeS001G014082P06LogY : Rat := ((-13983223993 : Rat) / 2185040031559)
theorem q11EdgeS001G014082P06LogK_exact : logRed q11EdgeS001G014082P06LogArgument = q11EdgeS001G014082P06LogK := by
  have hBridge1 : q11EdgeS001G014082P06LogArgument = N3.frac (309606117437304122914149674825829007521) (156797152873339593881901886338025000000) := rfl
  have hInt2 : (156797152873339593881901886338025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (61012446702278909108534981499549494881 : Int) * 309606117437304122914149674825829007521 + (-120473021306083181223185932513023316844 : Int) * 156797152873339593881901886338025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G014082P06LogArgument.num = (309606117437304122914149674825829007521 : Int) ∧ q11EdgeS001G014082P06LogArgument.den = (156797152873339593881901886338025000000 : Nat) := N3.canonical hInt2 (61012446702278909108534981499549494881) (-120473021306083181223185932513023316844) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 127 ≤ 309606117437304122914149674825829007521 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (309606117437304122914149674825829007521 : Nat) < 2 ^ (127 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 309606117437304122914149674825829007521 = 127 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 126 ≤ 156797152873339593881901886338025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (156797152873339593881901886338025000000 : Nat) < 2 ^ (126 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 156797152873339593881901886338025000000 = 126 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (156797152873339593881901886338025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (313594305746679187763803772676050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (309606117437304122914149674825829007521 : Int) * 1 * (313594305746679187763803772676050000000 : Int) = (309606117437304122914149674825829007521 : Int) * 156797152873339593881901886338025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS001G014082P06LogArgument / pow2z (1 : Int)) = N3.frac (309606117437304122914149674825829007521) (313594305746679187763803772676050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (313594305746679187763803772676050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 313594305746679187763803772676049999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (309606117437304122914149674825829007521 : Int) * 3 ≤ (4 : Int) * 313594305746679187763803772676050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 325558870674804382312766066226712977437 rfl
  have hBridge42 : (q11EdgeS001G014082P06LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (313594305746679187763803772676050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 313594305746679187763803772676049999999 rfl
  have hInt45 : (2 : Int) * 313594305746679187763803772676050000000 ≤ (309606117437304122914149674825829007521 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 301629740818553993214841479125387022563 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G014082P06LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (127 : Int) - 126 = 1 := rfl
  have he : (Nat.log2 q11EdgeS001G014082P06LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G014082P06LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 309606117437304122914149674825829007521 : Int) - (Nat.log2 156797152873339593881901886338025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G014082P06LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS001G014082P06LogDown_exact : rdn (q11EdgeS001G014082P06LogArgument / pow2z q11EdgeS001G014082P06LogK) = q11EdgeS001G014082P06LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G014082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G014082P06LogK]
  have hBridge8 : pow2z q11EdgeS001G014082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G014082P06LogArgument = N3.frac (309606117437304122914149674825829007521) (156797152873339593881901886338025000000) := rfl
  have hInt10 : (156797152873339593881901886338025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (313594305746679187763803772676050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (309606117437304122914149674825829007521 : Int) * 1 * (313594305746679187763803772676050000000 : Int) = (309606117437304122914149674825829007521 : Int) * 156797152873339593881901886338025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G014082P06LogArgument / pow2z q11EdgeS001G014082P06LogK) = N3.frac (309606117437304122914149674825829007521) (313594305746679187763803772676050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (313594305746679187763803772676050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1085528403783 : Int) * 313594305746679187763803772676050000000 ≤ (309606117437304122914149674825829007521 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 266951164263835093182394494556106503296 rfl
  have hInt18 : (309606117437304122914149674825829007521 : Int) * 1099511627776 < ((1085528403783 : Int)+1) * 313594305746679187763803772676050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 46643141482844094581409278119943496703 rfl
  have hBridge19 : (rdn (q11EdgeS001G014082P06LogArgument / pow2z q11EdgeS001G014082P06LogK)) = N3.frac (1085528403783) 1099511627776 := root129_rdn_cert (1085528403783 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G014082P06LogDown = N3.frac (1085528403783) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1085528403783 : Int) * 1099511627776 = (1085528403783 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G014082P06LogArgument / pow2z q11EdgeS001G014082P06LogK)) = q11EdgeS001G014082P06LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G014082P06LogUp_exact : rup (q11EdgeS001G014082P06LogArgument / pow2z q11EdgeS001G014082P06LogK) = q11EdgeS001G014082P06LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G014082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G014082P06LogK]
  have hBridge8 : pow2z q11EdgeS001G014082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G014082P06LogArgument = N3.frac (309606117437304122914149674825829007521) (156797152873339593881901886338025000000) := rfl
  have hInt10 : (156797152873339593881901886338025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (313594305746679187763803772676050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (309606117437304122914149674825829007521 : Int) * 1 * (313594305746679187763803772676050000000 : Int) = (309606117437304122914149674825829007521 : Int) * 156797152873339593881901886338025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G014082P06LogArgument / pow2z q11EdgeS001G014082P06LogK) = N3.frac (309606117437304122914149674825829007521) (313594305746679187763803772676050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (313594305746679187763803772676050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1085528403784 : Int)-1) * 313594305746679187763803772676050000000 < (309606117437304122914149674825829007521 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 266951164263835093182394494556106503295 rfl
  have hInt18 : (309606117437304122914149674825829007521 : Int) * 1099511627776 ≤ (1085528403784 : Int) * 313594305746679187763803772676050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 46643141482844094581409278119943496704 rfl
  have hBridge19 : (rup (q11EdgeS001G014082P06LogArgument / pow2z q11EdgeS001G014082P06LogK)) = N3.frac (1085528403784) 1099511627776 := root129_rup_cert (1085528403784 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G014082P06LogUp = N3.frac (135691050473) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1085528403784 : Int) * 137438953472 = (135691050473 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G014082P06LogArgument / pow2z q11EdgeS001G014082P06LogK)) = q11EdgeS001G014082P06LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G014082P06LogY_exact : logCoordinate q11EdgeS001G014082P06LogDown = q11EdgeS001G014082P06LogY := by
  have hBridge1 : q11EdgeS001G014082P06LogDown = N3.frac (1085528403783) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1085528403783 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-13983223993 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G014082P06LogDown - (1 : Rat)) = N3.frac (-13983223993) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1085528403783 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2185040031559 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G014082P06LogDown + (1 : Rat)) = N3.frac (2185040031559) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2185040031559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2185040031559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-13983223993 : Int) * 1099511627776 * (2185040031559 : Int) = (-13983223993 : Int) * 1099511627776 * (2185040031559 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G014082P06LogDown - (1 : Rat)) / (q11EdgeS001G014082P06LogDown + (1 : Rat))) = N3.frac (-13983223993) (2185040031559) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G014082P06LogDown = ((q11EdgeS001G014082P06LogDown - (1 : Rat)) / (q11EdgeS001G014082P06LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G014082P06LogDown = N3.frac (-13983223993) (2185040031559) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G014082P06LogY = N3.frac (-13983223993) (2185040031559) := rfl
  have hInt23 : (2185040031559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2185040031559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-13983223993 : Int) * 2185040031559 = (-13983223993 : Int) * 2185040031559 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G014082P06LogDown = q11EdgeS001G014082P06LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G014082P06LogH0 : Rat := ((1228019059976639977634572612152801273510126734852434280784829901459965929003463438686115374765890886014899083978109217417541364 : Rat) / 1228002295715050781233901894571707455291303187173989017199475361623740482006166818162714594286863270207026340202078562549818495)
def q11EdgeS001G014082P06LogH1 : Rat := ((85737299422232478594970819682795701994616560168903825982772511729725769182121707660949062324237170181 : Rat) / 257205577930638126306296548423100603830839457532008801495273712711424612597191822786506349694521198895)
def q11EdgeS001G014082P06LogH2 : Rat := ((10774677673354161986215901950167387863953860721699733298514170202000926637984 : Rat) / 53871812413927516986148630764141047488162688314386600304313393551076313347295)
def q11EdgeS001G014082P06LogH3 : Rat := ((322395209790335307361336021374752380277005183263545 : Rat) / 2256694583461978999586061190700091743438726673764739)
def q11EdgeS001G014082P06LogH4 : Rat := ((52520159109648058573451732 : Rat) / 472665594012020215881077619)
def q11EdgeS001G014082P06LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G014082P06LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G014082P06LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G014082P06LogP1 : Rat := ((195530553238410864049 : Rat) / 4774399939515355715970481)
def q11EdgeS001G014082P06LogP2 : Rat := ((38232197249719025234257318290590760674401 : Rat) / 22794894782444232319051123138384765085239663371361)
def q11EdgeS001G014082P06LogP3 : Rat := ((7475562679757611279472602218229548019817635392793112365509649 : Rat) / 108831944270560640376057839927557671693257956190680000614774532426416794641)
def q11EdgeS001G014082P06LogP4 : Rat := ((1461700906541422997167785447102781717125577809932668904823089222362998724336708801 : Rat) / 519607228142703285467265754390102229961291833397997578778330732750352752721599641992942120594992321)
def q11EdgeS001G014082P06LogP5 : Rat := ((285807186925131132152881775222130165259475772512012550030391690928484352296833249455296462655312795249 : Rat) / 2480812718616264204512933120346883748063238761967654580200960326512607034355892561944877968256289434761669374145613257676401)
def q11EdgeS001G014082P06LogP6 : Rat := ((55884037378984798253603622742002958647219737895234794259753329418529153100616734911845198851046747504119127072679512103201 : Rat) / 11844392093710416997225591672216341002036683682853179911778251040648833244964290585378971056038297559019753199868862116411154906553048775904766318881)
theorem q11EdgeS001G014082P06LogH6_exact : hsum (q11EdgeS001G014082P06LogY ^ 2) 6 0 = q11EdgeS001G014082P06LogH6 := by
  have hBridge1 : q11EdgeS001G014082P06LogY = N3.frac (-13983223993) (2185040031559) := rfl
  have hInt2 : (2185040031559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2185040031559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4774399939515355715970481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-13983223993 : Int) * (-13983223993 : Int) * (4774399939515355715970481 : Int) = (195530553238410864049 : Int) * 2185040031559 * 2185040031559 := rfl
  have hBridge6 : (q11EdgeS001G014082P06LogY * q11EdgeS001G014082P06LogY) = N3.frac (195530553238410864049) (4774399939515355715970481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G014082P06LogY ^ 2) = (q11EdgeS001G014082P06LogY * q11EdgeS001G014082P06LogY) := pow_two q11EdgeS001G014082P06LogY
  have hBridge8 : (q11EdgeS001G014082P06LogY ^ 2) = N3.frac (195530553238410864049) (4774399939515355715970481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G014082P06LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G014082P06LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G014082P06LogH5_exact : hsum (q11EdgeS001G014082P06LogY ^ 2) 5 1 = q11EdgeS001G014082P06LogH5 := by
  have hBridge1 : q11EdgeS001G014082P06LogY = N3.frac (-13983223993) (2185040031559) := rfl
  have hInt2 : (2185040031559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2185040031559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4774399939515355715970481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-13983223993 : Int) * (-13983223993 : Int) * (4774399939515355715970481 : Int) = (195530553238410864049 : Int) * 2185040031559 * 2185040031559 := rfl
  have hBridge6 : (q11EdgeS001G014082P06LogY * q11EdgeS001G014082P06LogY) = N3.frac (195530553238410864049) (4774399939515355715970481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G014082P06LogY ^ 2) = (q11EdgeS001G014082P06LogY * q11EdgeS001G014082P06LogY) := pow_two q11EdgeS001G014082P06LogY
  have hBridge8 : (q11EdgeS001G014082P06LogY ^ 2) = N3.frac (195530553238410864049) (4774399939515355715970481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G014082P06LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G014082P06LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4774399939515355715970481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (195530553238410864049 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4774399939515355715970481 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G014082P06LogY ^ 2) * q11EdgeS001G014082P06LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G014082P06LogY ^ 2) * q11EdgeS001G014082P06LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G014082P06LogY ^ 2) * q11EdgeS001G014082P06LogH6)) = q11EdgeS001G014082P06LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G014082P06LogY ^ 2) 5 0 q11EdgeS001G014082P06LogH6 q11EdgeS001G014082P06LogH5 q11EdgeS001G014082P06LogH6_exact hBridge32
theorem q11EdgeS001G014082P06LogH4_exact : hsum (q11EdgeS001G014082P06LogY ^ 2) 4 2 = q11EdgeS001G014082P06LogH4 := by
  have hBridge1 : q11EdgeS001G014082P06LogY = N3.frac (-13983223993) (2185040031559) := rfl
  have hInt2 : (2185040031559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2185040031559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4774399939515355715970481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-13983223993 : Int) * (-13983223993 : Int) * (4774399939515355715970481 : Int) = (195530553238410864049 : Int) * 2185040031559 * 2185040031559 := rfl
  have hBridge6 : (q11EdgeS001G014082P06LogY * q11EdgeS001G014082P06LogY) = N3.frac (195530553238410864049) (4774399939515355715970481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G014082P06LogY ^ 2) = (q11EdgeS001G014082P06LogY * q11EdgeS001G014082P06LogY) := pow_two q11EdgeS001G014082P06LogY
  have hBridge8 : (q11EdgeS001G014082P06LogY ^ 2) = N3.frac (195530553238410864049) (4774399939515355715970481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G014082P06LogH4 = N3.frac (52520159109648058573451732) (472665594012020215881077619) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G014082P06LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4774399939515355715970481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (52518399334668912875675291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (195530553238410864049 : Int) * (1 : Int) * (52518399334668912875675291 : Int) = (195530553238410864049 : Int) * 4774399939515355715970481 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G014082P06LogY ^ 2) * q11EdgeS001G014082P06LogH5) = N3.frac (195530553238410864049) (52518399334668912875675291) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (52518399334668912875675291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (472665594012020215881077619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 52518399334668912875675291 + (195530553238410864049 : Int) * 9) * (472665594012020215881077619 : Int) = (52520159109648058573451732 : Int) * 9 * 52518399334668912875675291 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G014082P06LogY ^ 2) * q11EdgeS001G014082P06LogH5)) = N3.frac (52520159109648058573451732) (472665594012020215881077619) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (472665594012020215881077619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (472665594012020215881077619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (52520159109648058573451732 : Int) * 472665594012020215881077619 = (52520159109648058573451732 : Int) * 472665594012020215881077619 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G014082P06LogY ^ 2) * q11EdgeS001G014082P06LogH5)) = q11EdgeS001G014082P06LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G014082P06LogY ^ 2) 4 1 q11EdgeS001G014082P06LogH5 q11EdgeS001G014082P06LogH4 q11EdgeS001G014082P06LogH5_exact hBridge32
theorem q11EdgeS001G014082P06LogH3_exact : hsum (q11EdgeS001G014082P06LogY ^ 2) 3 3 = q11EdgeS001G014082P06LogH3 := by
  have hBridge1 : q11EdgeS001G014082P06LogY = N3.frac (-13983223993) (2185040031559) := rfl
  have hInt2 : (2185040031559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2185040031559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4774399939515355715970481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-13983223993 : Int) * (-13983223993 : Int) * (4774399939515355715970481 : Int) = (195530553238410864049 : Int) * 2185040031559 * 2185040031559 := rfl
  have hBridge6 : (q11EdgeS001G014082P06LogY * q11EdgeS001G014082P06LogY) = N3.frac (195530553238410864049) (4774399939515355715970481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G014082P06LogY ^ 2) = (q11EdgeS001G014082P06LogY * q11EdgeS001G014082P06LogY) := pow_two q11EdgeS001G014082P06LogY
  have hBridge8 : (q11EdgeS001G014082P06LogY ^ 2) = N3.frac (195530553238410864049) (4774399939515355715970481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G014082P06LogH3 = N3.frac (322395209790335307361336021374752380277005183263545) (2256694583461978999586061190700091743438726673764739) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G014082P06LogH4 = N3.frac (52520159109648058573451732) (472665594012020215881077619) := rfl
  have hInt19 : (4774399939515355715970481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (472665594012020215881077619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2256694583461978999586061190700091743438726673764739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (195530553238410864049 : Int) * (52520159109648058573451732 : Int) * (2256694583461978999586061190700091743438726673764739 : Int) = (10269295766878849041565560453559785758515582868 : Int) * 4774399939515355715970481 * 472665594012020215881077619 := rfl
  have hBridge23 : ((q11EdgeS001G014082P06LogY ^ 2) * q11EdgeS001G014082P06LogH4) = N3.frac (10269295766878849041565560453559785758515582868) (2256694583461978999586061190700091743438726673764739) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2256694583461978999586061190700091743438726673764739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2256694583461978999586061190700091743438726673764739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2256694583461978999586061190700091743438726673764739 + (10269295766878849041565560453559785758515582868 : Int) * 7) * (2256694583461978999586061190700091743438726673764739 : Int) = (322395209790335307361336021374752380277005183263545 : Int) * 7 * 2256694583461978999586061190700091743438726673764739 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G014082P06LogY ^ 2) * q11EdgeS001G014082P06LogH4)) = N3.frac (322395209790335307361336021374752380277005183263545) (2256694583461978999586061190700091743438726673764739) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2256694583461978999586061190700091743438726673764739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2256694583461978999586061190700091743438726673764739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (322395209790335307361336021374752380277005183263545 : Int) * 2256694583461978999586061190700091743438726673764739 = (322395209790335307361336021374752380277005183263545 : Int) * 2256694583461978999586061190700091743438726673764739 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G014082P06LogY ^ 2) * q11EdgeS001G014082P06LogH4)) = q11EdgeS001G014082P06LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G014082P06LogY ^ 2) 3 2 q11EdgeS001G014082P06LogH4 q11EdgeS001G014082P06LogH3 q11EdgeS001G014082P06LogH4_exact hBridge32
theorem q11EdgeS001G014082P06LogH2_exact : hsum (q11EdgeS001G014082P06LogY ^ 2) 2 4 = q11EdgeS001G014082P06LogH2 := by
  have hBridge1 : q11EdgeS001G014082P06LogY = N3.frac (-13983223993) (2185040031559) := rfl
  have hInt2 : (2185040031559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2185040031559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4774399939515355715970481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-13983223993 : Int) * (-13983223993 : Int) * (4774399939515355715970481 : Int) = (195530553238410864049 : Int) * 2185040031559 * 2185040031559 := rfl
  have hBridge6 : (q11EdgeS001G014082P06LogY * q11EdgeS001G014082P06LogY) = N3.frac (195530553238410864049) (4774399939515355715970481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G014082P06LogY ^ 2) = (q11EdgeS001G014082P06LogY * q11EdgeS001G014082P06LogY) := pow_two q11EdgeS001G014082P06LogY
  have hBridge8 : (q11EdgeS001G014082P06LogY ^ 2) = N3.frac (195530553238410864049) (4774399939515355715970481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G014082P06LogH2 = N3.frac (10774677673354161986215901950167387863953860721699733298514170202000926637984) (53871812413927516986148630764141047488162688314386600304313393551076313347295) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G014082P06LogH3 = N3.frac (322395209790335307361336021374752380277005183263545) (2256694583461978999586061190700091743438726673764739) := rfl
  have hInt19 : (4774399939515355715970481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2256694583461978999586061190700091743438726673764739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10774362482785503397229726152828209497632537662877320060862678710215262669459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (195530553238410864049 : Int) * (322395209790335307361336021374752380277005183263545 : Int) * (10774362482785503397229726152828209497632537662877320060862678710215262669459 : Int) = (63038113731717797235159467835673264264611764482647530298298357132793705 : Int) * 4774399939515355715970481 * 2256694583461978999586061190700091743438726673764739 := rfl
  have hBridge23 : ((q11EdgeS001G014082P06LogY ^ 2) * q11EdgeS001G014082P06LogH3) = N3.frac (63038113731717797235159467835673264264611764482647530298298357132793705) (10774362482785503397229726152828209497632537662877320060862678710215262669459) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10774362482785503397229726152828209497632537662877320060862678710215262669459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (53871812413927516986148630764141047488162688314386600304313393551076313347295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10774362482785503397229726152828209497632537662877320060862678710215262669459 + (63038113731717797235159467835673264264611764482647530298298357132793705 : Int) * 5) * (53871812413927516986148630764141047488162688314386600304313393551076313347295 : Int) = (10774677673354161986215901950167387863953860721699733298514170202000926637984 : Int) * 5 * 10774362482785503397229726152828209497632537662877320060862678710215262669459 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G014082P06LogY ^ 2) * q11EdgeS001G014082P06LogH3)) = N3.frac (10774677673354161986215901950167387863953860721699733298514170202000926637984) (53871812413927516986148630764141047488162688314386600304313393551076313347295) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (53871812413927516986148630764141047488162688314386600304313393551076313347295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (53871812413927516986148630764141047488162688314386600304313393551076313347295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10774677673354161986215901950167387863953860721699733298514170202000926637984 : Int) * 53871812413927516986148630764141047488162688314386600304313393551076313347295 = (10774677673354161986215901950167387863953860721699733298514170202000926637984 : Int) * 53871812413927516986148630764141047488162688314386600304313393551076313347295 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G014082P06LogY ^ 2) * q11EdgeS001G014082P06LogH3)) = q11EdgeS001G014082P06LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G014082P06LogY ^ 2) 2 3 q11EdgeS001G014082P06LogH3 q11EdgeS001G014082P06LogH2 q11EdgeS001G014082P06LogH3_exact hBridge32
theorem q11EdgeS001G014082P06LogH1_exact : hsum (q11EdgeS001G014082P06LogY ^ 2) 1 5 = q11EdgeS001G014082P06LogH1 := by
  have hBridge1 : q11EdgeS001G014082P06LogY = N3.frac (-13983223993) (2185040031559) := rfl
  have hInt2 : (2185040031559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2185040031559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4774399939515355715970481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-13983223993 : Int) * (-13983223993 : Int) * (4774399939515355715970481 : Int) = (195530553238410864049 : Int) * 2185040031559 * 2185040031559 := rfl
  have hBridge6 : (q11EdgeS001G014082P06LogY * q11EdgeS001G014082P06LogY) = N3.frac (195530553238410864049) (4774399939515355715970481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G014082P06LogY ^ 2) = (q11EdgeS001G014082P06LogY * q11EdgeS001G014082P06LogY) := pow_two q11EdgeS001G014082P06LogY
  have hBridge8 : (q11EdgeS001G014082P06LogY ^ 2) = N3.frac (195530553238410864049) (4774399939515355715970481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G014082P06LogH1 = N3.frac (85737299422232478594970819682795701994616560168903825982772511729725769182121707660949062324237170181) (257205577930638126306296548423100603830839457532008801495273712711424612597191822786506349694521198895) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G014082P06LogH2 = N3.frac (10774677673354161986215901950167387863953860721699733298514170202000926637984) (53871812413927516986148630764141047488162688314386600304313393551076313347295) := rfl
  have hInt19 : (4774399939515355715970481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (53871812413927516986148630764141047488162688314386600304313393551076313347295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (257205577930638126306296548423100603830839457532008801495273712711424612597191822786506349694521198895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (195530553238410864049 : Int) * (10774677673354161986215901950167387863953860721699733298514170202000926637984 : Int) * (257205577930638126306296548423100603830839457532008801495273712711424612597191822786506349694521198895 : Int) = (2106778686436492871970208428834051003407658234225484347940825917564983057766732113612426063437216 : Int) * 4774399939515355715970481 * 53871812413927516986148630764141047488162688314386600304313393551076313347295 := rfl
  have hBridge23 : ((q11EdgeS001G014082P06LogY ^ 2) * q11EdgeS001G014082P06LogH2) = N3.frac (2106778686436492871970208428834051003407658234225484347940825917564983057766732113612426063437216) (257205577930638126306296548423100603830839457532008801495273712711424612597191822786506349694521198895) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (257205577930638126306296548423100603830839457532008801495273712711424612597191822786506349694521198895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (257205577930638126306296548423100603830839457532008801495273712711424612597191822786506349694521198895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 257205577930638126306296548423100603830839457532008801495273712711424612597191822786506349694521198895 + (2106778686436492871970208428834051003407658234225484347940825917564983057766732113612426063437216 : Int) * 3) * (257205577930638126306296548423100603830839457532008801495273712711424612597191822786506349694521198895 : Int) = (85737299422232478594970819682795701994616560168903825982772511729725769182121707660949062324237170181 : Int) * 3 * 257205577930638126306296548423100603830839457532008801495273712711424612597191822786506349694521198895 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G014082P06LogY ^ 2) * q11EdgeS001G014082P06LogH2)) = N3.frac (85737299422232478594970819682795701994616560168903825982772511729725769182121707660949062324237170181) (257205577930638126306296548423100603830839457532008801495273712711424612597191822786506349694521198895) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (257205577930638126306296548423100603830839457532008801495273712711424612597191822786506349694521198895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (257205577930638126306296548423100603830839457532008801495273712711424612597191822786506349694521198895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (85737299422232478594970819682795701994616560168903825982772511729725769182121707660949062324237170181 : Int) * 257205577930638126306296548423100603830839457532008801495273712711424612597191822786506349694521198895 = (85737299422232478594970819682795701994616560168903825982772511729725769182121707660949062324237170181 : Int) * 257205577930638126306296548423100603830839457532008801495273712711424612597191822786506349694521198895 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G014082P06LogY ^ 2) * q11EdgeS001G014082P06LogH2)) = q11EdgeS001G014082P06LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G014082P06LogY ^ 2) 1 4 q11EdgeS001G014082P06LogH2 q11EdgeS001G014082P06LogH1 q11EdgeS001G014082P06LogH2_exact hBridge32
theorem q11EdgeS001G014082P06LogH0_exact : hsum (q11EdgeS001G014082P06LogY ^ 2) 0 6 = q11EdgeS001G014082P06LogH0 := by
  have hBridge1 : q11EdgeS001G014082P06LogY = N3.frac (-13983223993) (2185040031559) := rfl
  have hInt2 : (2185040031559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2185040031559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4774399939515355715970481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-13983223993 : Int) * (-13983223993 : Int) * (4774399939515355715970481 : Int) = (195530553238410864049 : Int) * 2185040031559 * 2185040031559 := rfl
  have hBridge6 : (q11EdgeS001G014082P06LogY * q11EdgeS001G014082P06LogY) = N3.frac (195530553238410864049) (4774399939515355715970481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G014082P06LogY ^ 2) = (q11EdgeS001G014082P06LogY * q11EdgeS001G014082P06LogY) := pow_two q11EdgeS001G014082P06LogY
  have hBridge8 : (q11EdgeS001G014082P06LogY ^ 2) = N3.frac (195530553238410864049) (4774399939515355715970481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G014082P06LogH0 = N3.frac (1228019059976639977634572612152801273510126734852434280784829901459965929003463438686115374765890886014899083978109217417541364) (1228002295715050781233901894571707455291303187173989017199475361623740482006166818162714594286863270207026340202078562549818495) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G014082P06LogH1 = N3.frac (85737299422232478594970819682795701994616560168903825982772511729725769182121707660949062324237170181) (257205577930638126306296548423100603830839457532008801495273712711424612597191822786506349694521198895) := rfl
  have hInt19 : (4774399939515355715970481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (257205577930638126306296548423100603830839457532008801495273712711424612597191822786506349694521198895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1228002295715050781233901894571707455291303187173989017199475361623740482006166818162714594286863270207026340202078562549818495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (195530553238410864049 : Int) * (85737299422232478594970819682795701994616560168903825982772511729725769182121707660949062324237170181 : Int) * (1228002295715050781233901894571707455291303187173989017199475361623740482006166818162714594286863270207026340202078562549818495 : Int) = (16764261589196400670717581093818218823547678445263585354539836225446997296620523400780479027615807872743776030654867722869 : Int) * 4774399939515355715970481 * 257205577930638126306296548423100603830839457532008801495273712711424612597191822786506349694521198895 := rfl
  have hBridge23 : ((q11EdgeS001G014082P06LogY ^ 2) * q11EdgeS001G014082P06LogH1) = N3.frac (16764261589196400670717581093818218823547678445263585354539836225446997296620523400780479027615807872743776030654867722869) (1228002295715050781233901894571707455291303187173989017199475361623740482006166818162714594286863270207026340202078562549818495) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1228002295715050781233901894571707455291303187173989017199475361623740482006166818162714594286863270207026340202078562549818495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1228002295715050781233901894571707455291303187173989017199475361623740482006166818162714594286863270207026340202078562549818495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1228002295715050781233901894571707455291303187173989017199475361623740482006166818162714594286863270207026340202078562549818495 + (16764261589196400670717581093818218823547678445263585354539836225446997296620523400780479027615807872743776030654867722869 : Int) * 1) * (1228002295715050781233901894571707455291303187173989017199475361623740482006166818162714594286863270207026340202078562549818495 : Int) = (1228019059976639977634572612152801273510126734852434280784829901459965929003463438686115374765890886014899083978109217417541364 : Int) * 1 * 1228002295715050781233901894571707455291303187173989017199475361623740482006166818162714594286863270207026340202078562549818495 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G014082P06LogY ^ 2) * q11EdgeS001G014082P06LogH1)) = N3.frac (1228019059976639977634572612152801273510126734852434280784829901459965929003463438686115374765890886014899083978109217417541364) (1228002295715050781233901894571707455291303187173989017199475361623740482006166818162714594286863270207026340202078562549818495) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1228002295715050781233901894571707455291303187173989017199475361623740482006166818162714594286863270207026340202078562549818495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1228002295715050781233901894571707455291303187173989017199475361623740482006166818162714594286863270207026340202078562549818495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1228019059976639977634572612152801273510126734852434280784829901459965929003463438686115374765890886014899083978109217417541364 : Int) * 1228002295715050781233901894571707455291303187173989017199475361623740482006166818162714594286863270207026340202078562549818495 = (1228019059976639977634572612152801273510126734852434280784829901459965929003463438686115374765890886014899083978109217417541364 : Int) * 1228002295715050781233901894571707455291303187173989017199475361623740482006166818162714594286863270207026340202078562549818495 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G014082P06LogY ^ 2) * q11EdgeS001G014082P06LogH1)) = q11EdgeS001G014082P06LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G014082P06LogY ^ 2) 0 5 q11EdgeS001G014082P06LogH1 q11EdgeS001G014082P06LogH0 q11EdgeS001G014082P06LogH1_exact hBridge32
theorem q11EdgeS001G014082P06LogP0_exact : (q11EdgeS001G014082P06LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G014082P06LogP0 := by
  have hBridge1 : q11EdgeS001G014082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G014082P06LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G014082P06LogP1_exact : (q11EdgeS001G014082P06LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G014082P06LogP1 := by
  have hBridge1 : q11EdgeS001G014082P06LogP1 = N3.frac (195530553238410864049) (4774399939515355715970481) := rfl
  have hBridge2 : q11EdgeS001G014082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G014082P06LogY = N3.frac (-13983223993) (2185040031559) := rfl
  have hInt4 : (2185040031559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2185040031559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4774399939515355715970481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-13983223993 : Int) * (-13983223993 : Int) * (4774399939515355715970481 : Int) = (195530553238410864049 : Int) * 2185040031559 * 2185040031559 := rfl
  have hBridge8 : (q11EdgeS001G014082P06LogY * q11EdgeS001G014082P06LogY) = N3.frac (195530553238410864049) (4774399939515355715970481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G014082P06LogY ^ 2) = (q11EdgeS001G014082P06LogY * q11EdgeS001G014082P06LogY) := pow_two q11EdgeS001G014082P06LogY
  have hBridge10 : (q11EdgeS001G014082P06LogY ^ 2) = N3.frac (195530553238410864049) (4774399939515355715970481) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4774399939515355715970481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4774399939515355715970481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (195530553238410864049 : Int) * (4774399939515355715970481 : Int) = (195530553238410864049 : Int) * 1 * 4774399939515355715970481 := rfl
  have hBridge15 : (q11EdgeS001G014082P06LogP0 * (q11EdgeS001G014082P06LogY ^ 2)) = N3.frac (195530553238410864049) (4774399939515355715970481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4774399939515355715970481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4774399939515355715970481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (195530553238410864049 : Int) * 4774399939515355715970481 = (195530553238410864049 : Int) * 4774399939515355715970481 := rfl
  have hBridge19 : (q11EdgeS001G014082P06LogP0 * (q11EdgeS001G014082P06LogY ^ 2)) = q11EdgeS001G014082P06LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G014082P06LogY ^ 2) 0 q11EdgeS001G014082P06LogP0 q11EdgeS001G014082P06LogP1 q11EdgeS001G014082P06LogP0_exact hBridge19
theorem q11EdgeS001G014082P06LogP2_exact : (q11EdgeS001G014082P06LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G014082P06LogP2 := by
  have hBridge1 : q11EdgeS001G014082P06LogP2 = N3.frac (38232197249719025234257318290590760674401) (22794894782444232319051123138384765085239663371361) := rfl
  have hBridge2 : q11EdgeS001G014082P06LogP1 = N3.frac (195530553238410864049) (4774399939515355715970481) := rfl
  have hBridge3 : q11EdgeS001G014082P06LogY = N3.frac (-13983223993) (2185040031559) := rfl
  have hInt4 : (2185040031559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2185040031559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4774399939515355715970481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-13983223993 : Int) * (-13983223993 : Int) * (4774399939515355715970481 : Int) = (195530553238410864049 : Int) * 2185040031559 * 2185040031559 := rfl
  have hBridge8 : (q11EdgeS001G014082P06LogY * q11EdgeS001G014082P06LogY) = N3.frac (195530553238410864049) (4774399939515355715970481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G014082P06LogY ^ 2) = (q11EdgeS001G014082P06LogY * q11EdgeS001G014082P06LogY) := pow_two q11EdgeS001G014082P06LogY
  have hBridge10 : (q11EdgeS001G014082P06LogY ^ 2) = N3.frac (195530553238410864049) (4774399939515355715970481) := hBridge9.trans hBridge8
  have hInt11 : (4774399939515355715970481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4774399939515355715970481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (22794894782444232319051123138384765085239663371361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (195530553238410864049 : Int) * (195530553238410864049 : Int) * (22794894782444232319051123138384765085239663371361 : Int) = (38232197249719025234257318290590760674401 : Int) * 4774399939515355715970481 * 4774399939515355715970481 := rfl
  have hBridge15 : (q11EdgeS001G014082P06LogP1 * (q11EdgeS001G014082P06LogY ^ 2)) = N3.frac (38232197249719025234257318290590760674401) (22794894782444232319051123138384765085239663371361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (22794894782444232319051123138384765085239663371361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (22794894782444232319051123138384765085239663371361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (38232197249719025234257318290590760674401 : Int) * 22794894782444232319051123138384765085239663371361 = (38232197249719025234257318290590760674401 : Int) * 22794894782444232319051123138384765085239663371361 := rfl
  have hBridge19 : (q11EdgeS001G014082P06LogP1 * (q11EdgeS001G014082P06LogY ^ 2)) = q11EdgeS001G014082P06LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G014082P06LogY ^ 2) 1 q11EdgeS001G014082P06LogP1 q11EdgeS001G014082P06LogP2 q11EdgeS001G014082P06LogP1_exact hBridge19
theorem q11EdgeS001G014082P06LogP3_exact : (q11EdgeS001G014082P06LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G014082P06LogP3 := by
  have hBridge1 : q11EdgeS001G014082P06LogP3 = N3.frac (7475562679757611279472602218229548019817635392793112365509649) (108831944270560640376057839927557671693257956190680000614774532426416794641) := rfl
  have hBridge2 : q11EdgeS001G014082P06LogP2 = N3.frac (38232197249719025234257318290590760674401) (22794894782444232319051123138384765085239663371361) := rfl
  have hBridge3 : q11EdgeS001G014082P06LogY = N3.frac (-13983223993) (2185040031559) := rfl
  have hInt4 : (2185040031559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2185040031559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4774399939515355715970481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-13983223993 : Int) * (-13983223993 : Int) * (4774399939515355715970481 : Int) = (195530553238410864049 : Int) * 2185040031559 * 2185040031559 := rfl
  have hBridge8 : (q11EdgeS001G014082P06LogY * q11EdgeS001G014082P06LogY) = N3.frac (195530553238410864049) (4774399939515355715970481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G014082P06LogY ^ 2) = (q11EdgeS001G014082P06LogY * q11EdgeS001G014082P06LogY) := pow_two q11EdgeS001G014082P06LogY
  have hBridge10 : (q11EdgeS001G014082P06LogY ^ 2) = N3.frac (195530553238410864049) (4774399939515355715970481) := hBridge9.trans hBridge8
  have hInt11 : (22794894782444232319051123138384765085239663371361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4774399939515355715970481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (108831944270560640376057839927557671693257956190680000614774532426416794641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (38232197249719025234257318290590760674401 : Int) * (195530553238410864049 : Int) * (108831944270560640376057839927557671693257956190680000614774532426416794641 : Int) = (7475562679757611279472602218229548019817635392793112365509649 : Int) * 22794894782444232319051123138384765085239663371361 * 4774399939515355715970481 := rfl
  have hBridge15 : (q11EdgeS001G014082P06LogP2 * (q11EdgeS001G014082P06LogY ^ 2)) = N3.frac (7475562679757611279472602218229548019817635392793112365509649) (108831944270560640376057839927557671693257956190680000614774532426416794641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (108831944270560640376057839927557671693257956190680000614774532426416794641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (108831944270560640376057839927557671693257956190680000614774532426416794641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7475562679757611279472602218229548019817635392793112365509649 : Int) * 108831944270560640376057839927557671693257956190680000614774532426416794641 = (7475562679757611279472602218229548019817635392793112365509649 : Int) * 108831944270560640376057839927557671693257956190680000614774532426416794641 := rfl
  have hBridge19 : (q11EdgeS001G014082P06LogP2 * (q11EdgeS001G014082P06LogY ^ 2)) = q11EdgeS001G014082P06LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G014082P06LogY ^ 2) 2 q11EdgeS001G014082P06LogP2 q11EdgeS001G014082P06LogP3 q11EdgeS001G014082P06LogP2_exact hBridge19
theorem q11EdgeS001G014082P06LogP4_exact : (q11EdgeS001G014082P06LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G014082P06LogP4 := by
  have hBridge1 : q11EdgeS001G014082P06LogP4 = N3.frac (1461700906541422997167785447102781717125577809932668904823089222362998724336708801) (519607228142703285467265754390102229961291833397997578778330732750352752721599641992942120594992321) := rfl
  have hBridge2 : q11EdgeS001G014082P06LogP3 = N3.frac (7475562679757611279472602218229548019817635392793112365509649) (108831944270560640376057839927557671693257956190680000614774532426416794641) := rfl
  have hBridge3 : q11EdgeS001G014082P06LogY = N3.frac (-13983223993) (2185040031559) := rfl
  have hInt4 : (2185040031559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2185040031559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4774399939515355715970481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-13983223993 : Int) * (-13983223993 : Int) * (4774399939515355715970481 : Int) = (195530553238410864049 : Int) * 2185040031559 * 2185040031559 := rfl
  have hBridge8 : (q11EdgeS001G014082P06LogY * q11EdgeS001G014082P06LogY) = N3.frac (195530553238410864049) (4774399939515355715970481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G014082P06LogY ^ 2) = (q11EdgeS001G014082P06LogY * q11EdgeS001G014082P06LogY) := pow_two q11EdgeS001G014082P06LogY
  have hBridge10 : (q11EdgeS001G014082P06LogY ^ 2) = N3.frac (195530553238410864049) (4774399939515355715970481) := hBridge9.trans hBridge8
  have hInt11 : (108831944270560640376057839927557671693257956190680000614774532426416794641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4774399939515355715970481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (519607228142703285467265754390102229961291833397997578778330732750352752721599641992942120594992321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7475562679757611279472602218229548019817635392793112365509649 : Int) * (195530553238410864049 : Int) * (519607228142703285467265754390102229961291833397997578778330732750352752721599641992942120594992321 : Int) = (1461700906541422997167785447102781717125577809932668904823089222362998724336708801 : Int) * 108831944270560640376057839927557671693257956190680000614774532426416794641 * 4774399939515355715970481 := rfl
  have hBridge15 : (q11EdgeS001G014082P06LogP3 * (q11EdgeS001G014082P06LogY ^ 2)) = N3.frac (1461700906541422997167785447102781717125577809932668904823089222362998724336708801) (519607228142703285467265754390102229961291833397997578778330732750352752721599641992942120594992321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (519607228142703285467265754390102229961291833397997578778330732750352752721599641992942120594992321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (519607228142703285467265754390102229961291833397997578778330732750352752721599641992942120594992321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1461700906541422997167785447102781717125577809932668904823089222362998724336708801 : Int) * 519607228142703285467265754390102229961291833397997578778330732750352752721599641992942120594992321 = (1461700906541422997167785447102781717125577809932668904823089222362998724336708801 : Int) * 519607228142703285467265754390102229961291833397997578778330732750352752721599641992942120594992321 := rfl
  have hBridge19 : (q11EdgeS001G014082P06LogP3 * (q11EdgeS001G014082P06LogY ^ 2)) = q11EdgeS001G014082P06LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G014082P06LogY ^ 2) 3 q11EdgeS001G014082P06LogP3 q11EdgeS001G014082P06LogP4 q11EdgeS001G014082P06LogP3_exact hBridge19
theorem q11EdgeS001G014082P06LogP5_exact : (q11EdgeS001G014082P06LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G014082P06LogP5 := by
  have hBridge1 : q11EdgeS001G014082P06LogP5 = N3.frac (285807186925131132152881775222130165259475772512012550030391690928484352296833249455296462655312795249) (2480812718616264204512933120346883748063238761967654580200960326512607034355892561944877968256289434761669374145613257676401) := rfl
  have hBridge2 : q11EdgeS001G014082P06LogP4 = N3.frac (1461700906541422997167785447102781717125577809932668904823089222362998724336708801) (519607228142703285467265754390102229961291833397997578778330732750352752721599641992942120594992321) := rfl
  have hBridge3 : q11EdgeS001G014082P06LogY = N3.frac (-13983223993) (2185040031559) := rfl
  have hInt4 : (2185040031559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2185040031559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4774399939515355715970481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-13983223993 : Int) * (-13983223993 : Int) * (4774399939515355715970481 : Int) = (195530553238410864049 : Int) * 2185040031559 * 2185040031559 := rfl
  have hBridge8 : (q11EdgeS001G014082P06LogY * q11EdgeS001G014082P06LogY) = N3.frac (195530553238410864049) (4774399939515355715970481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G014082P06LogY ^ 2) = (q11EdgeS001G014082P06LogY * q11EdgeS001G014082P06LogY) := pow_two q11EdgeS001G014082P06LogY
  have hBridge10 : (q11EdgeS001G014082P06LogY ^ 2) = N3.frac (195530553238410864049) (4774399939515355715970481) := hBridge9.trans hBridge8
  have hInt11 : (519607228142703285467265754390102229961291833397997578778330732750352752721599641992942120594992321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4774399939515355715970481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2480812718616264204512933120346883748063238761967654580200960326512607034355892561944877968256289434761669374145613257676401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1461700906541422997167785447102781717125577809932668904823089222362998724336708801 : Int) * (195530553238410864049 : Int) * (2480812718616264204512933120346883748063238761967654580200960326512607034355892561944877968256289434761669374145613257676401 : Int) = (285807186925131132152881775222130165259475772512012550030391690928484352296833249455296462655312795249 : Int) * 519607228142703285467265754390102229961291833397997578778330732750352752721599641992942120594992321 * 4774399939515355715970481 := rfl
  have hBridge15 : (q11EdgeS001G014082P06LogP4 * (q11EdgeS001G014082P06LogY ^ 2)) = N3.frac (285807186925131132152881775222130165259475772512012550030391690928484352296833249455296462655312795249) (2480812718616264204512933120346883748063238761967654580200960326512607034355892561944877968256289434761669374145613257676401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2480812718616264204512933120346883748063238761967654580200960326512607034355892561944877968256289434761669374145613257676401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2480812718616264204512933120346883748063238761967654580200960326512607034355892561944877968256289434761669374145613257676401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (285807186925131132152881775222130165259475772512012550030391690928484352296833249455296462655312795249 : Int) * 2480812718616264204512933120346883748063238761967654580200960326512607034355892561944877968256289434761669374145613257676401 = (285807186925131132152881775222130165259475772512012550030391690928484352296833249455296462655312795249 : Int) * 2480812718616264204512933120346883748063238761967654580200960326512607034355892561944877968256289434761669374145613257676401 := rfl
  have hBridge19 : (q11EdgeS001G014082P06LogP4 * (q11EdgeS001G014082P06LogY ^ 2)) = q11EdgeS001G014082P06LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G014082P06LogY ^ 2) 4 q11EdgeS001G014082P06LogP4 q11EdgeS001G014082P06LogP5 q11EdgeS001G014082P06LogP4_exact hBridge19
theorem q11EdgeS001G014082P06LogP6_exact : (q11EdgeS001G014082P06LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G014082P06LogP6 := by
  have hBridge1 : q11EdgeS001G014082P06LogP6 = N3.frac (55884037378984798253603622742002958647219737895234794259753329418529153100616734911845198851046747504119127072679512103201) (11844392093710416997225591672216341002036683682853179911778251040648833244964290585378971056038297559019753199868862116411154906553048775904766318881) := rfl
  have hBridge2 : q11EdgeS001G014082P06LogP5 = N3.frac (285807186925131132152881775222130165259475772512012550030391690928484352296833249455296462655312795249) (2480812718616264204512933120346883748063238761967654580200960326512607034355892561944877968256289434761669374145613257676401) := rfl
  have hBridge3 : q11EdgeS001G014082P06LogY = N3.frac (-13983223993) (2185040031559) := rfl
  have hInt4 : (2185040031559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2185040031559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4774399939515355715970481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-13983223993 : Int) * (-13983223993 : Int) * (4774399939515355715970481 : Int) = (195530553238410864049 : Int) * 2185040031559 * 2185040031559 := rfl
  have hBridge8 : (q11EdgeS001G014082P06LogY * q11EdgeS001G014082P06LogY) = N3.frac (195530553238410864049) (4774399939515355715970481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G014082P06LogY ^ 2) = (q11EdgeS001G014082P06LogY * q11EdgeS001G014082P06LogY) := pow_two q11EdgeS001G014082P06LogY
  have hBridge10 : (q11EdgeS001G014082P06LogY ^ 2) = N3.frac (195530553238410864049) (4774399939515355715970481) := hBridge9.trans hBridge8
  have hInt11 : (2480812718616264204512933120346883748063238761967654580200960326512607034355892561944877968256289434761669374145613257676401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4774399939515355715970481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11844392093710416997225591672216341002036683682853179911778251040648833244964290585378971056038297559019753199868862116411154906553048775904766318881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (285807186925131132152881775222130165259475772512012550030391690928484352296833249455296462655312795249 : Int) * (195530553238410864049 : Int) * (11844392093710416997225591672216341002036683682853179911778251040648833244964290585378971056038297559019753199868862116411154906553048775904766318881 : Int) = (55884037378984798253603622742002958647219737895234794259753329418529153100616734911845198851046747504119127072679512103201 : Int) * 2480812718616264204512933120346883748063238761967654580200960326512607034355892561944877968256289434761669374145613257676401 * 4774399939515355715970481 := rfl
  have hBridge15 : (q11EdgeS001G014082P06LogP5 * (q11EdgeS001G014082P06LogY ^ 2)) = N3.frac (55884037378984798253603622742002958647219737895234794259753329418529153100616734911845198851046747504119127072679512103201) (11844392093710416997225591672216341002036683682853179911778251040648833244964290585378971056038297559019753199868862116411154906553048775904766318881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11844392093710416997225591672216341002036683682853179911778251040648833244964290585378971056038297559019753199868862116411154906553048775904766318881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11844392093710416997225591672216341002036683682853179911778251040648833244964290585378971056038297559019753199868862116411154906553048775904766318881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (55884037378984798253603622742002958647219737895234794259753329418529153100616734911845198851046747504119127072679512103201 : Int) * 11844392093710416997225591672216341002036683682853179911778251040648833244964290585378971056038297559019753199868862116411154906553048775904766318881 = (55884037378984798253603622742002958647219737895234794259753329418529153100616734911845198851046747504119127072679512103201 : Int) * 11844392093710416997225591672216341002036683682853179911778251040648833244964290585378971056038297559019753199868862116411154906553048775904766318881 := rfl
  have hBridge19 : (q11EdgeS001G014082P06LogP5 * (q11EdgeS001G014082P06LogY ^ 2)) = q11EdgeS001G014082P06LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G014082P06LogY ^ 2) 5 q11EdgeS001G014082P06LogP5 q11EdgeS001G014082P06LogP6 q11EdgeS001G014082P06LogP5_exact hBridge19
def q11EdgeS001G014082P06LogPositive : QI := ⟨((748050482649 : Rat) / 1099511627776), ((748050482651 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G014082P06LogPositive_exact : logPos q11EdgeS001G014082P06LogArgument q11EdgeS001G014082P06LogK = q11EdgeS001G014082P06LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G014082P06LogArgument q11EdgeS001G014082P06LogK q11EdgeS001G014082P06LogDown q11EdgeS001G014082P06LogUp q11EdgeS001G014082P06LogY q11EdgeS001G014082P06LogH0 q11EdgeS001G014082P06LogP6 q11EdgeS001G014082P06LogPositive
    q11EdgeS001G014082P06LogDown_exact q11EdgeS001G014082P06LogUp_exact q11EdgeS001G014082P06LogY_exact q11EdgeS001G014082P06LogH0_exact q11EdgeS001G014082P06LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G014082P06LogDown = N3.frac (1085528403783) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G014082P06LogUp = N3.frac (135691050473) (137438953472) := rfl
  have hBridge6 : q11EdgeS001G014082P06LogY = N3.frac (-13983223993) (2185040031559) := rfl
  have hBridge7 : q11EdgeS001G014082P06LogH0 = N3.frac (1228019059976639977634572612152801273510126734852434280784829901459965929003463438686115374765890886014899083978109217417541364) (1228002295715050781233901894571707455291303187173989017199475361623740482006166818162714594286863270207026340202078562549818495) := rfl
  have hBridge8 : q11EdgeS001G014082P06LogP6 = N3.frac (55884037378984798253603622742002958647219737895234794259753329418529153100616734911845198851046747504119127072679512103201) (11844392093710416997225591672216341002036683682853179911778251040648833244964290585378971056038297559019753199868862116411154906553048775904766318881) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1085528403783 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1085528403782 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G014082P06LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2185040031559 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2185040031558 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-13983223993 : Int) * 1 < (0 : Int) * 2185040031559 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13983223992 rfl
  have hBridge16 : q11EdgeS001G014082P06LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G014082P06LogY) = N3.frac (13983223993) (2185040031559) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-13983223993) (2185040031559))
  have hInt18 : (2185040031559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1228002295715050781233901894571707455291303187173989017199475361623740482006166818162714594286863270207026340202078562549818495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2683234174983739009498612600675673548898224697640890246165461037960580840286380615990876511497677601032278778858694012751252759824521883705 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-13983223993 : Int) * (1228019059976639977634572612152801273510126734852434280784829901459965929003463438686115374765890886014899083978109217417541364 : Int) * (2683234174983739009498612600675673548898224697640890246165461037960580840286380615990876511497677601032278778858694012751252759824521883705 : Int) = (-17171665583326658154782739136555734149907759487259308349526132348518821307403764535933972904392592195343565026556418695767417900154746452 : Int) * 2185040031559 * 1228002295715050781233901894571707455291303187173989017199475361623740482006166818162714594286863270207026340202078562549818495 := rfl
  have hBridge22 : (q11EdgeS001G014082P06LogY * q11EdgeS001G014082P06LogH0) = N3.frac (-17171665583326658154782739136555734149907759487259308349526132348518821307403764535933972904392592195343565026556418695767417900154746452) (2683234174983739009498612600675673548898224697640890246165461037960580840286380615990876511497677601032278778858694012751252759824521883705) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2683234174983739009498612600675673548898224697640890246165461037960580840286380615990876511497677601032278778858694012751252759824521883705 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2683234174983739009498612600675673548898224697640890246165461037960580840286380615990876511497677601032278778858694012751252759824521883705 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-17171665583326658154782739136555734149907759487259308349526132348518821307403764535933972904392592195343565026556418695767417900154746452 : Int) * (2683234174983739009498612600675673548898224697640890246165461037960580840286380615990876511497677601032278778858694012751252759824521883705 : Int) = (-34343331166653316309565478273111468299815518974518616699052264697037642614807529071867945808785184390687130053112837391534835800309492904 : Int) * 1 * 2683234174983739009498612600675673548898224697640890246165461037960580840286380615990876511497677601032278778858694012751252759824521883705 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G014082P06LogY * q11EdgeS001G014082P06LogH0)) = N3.frac (-34343331166653316309565478273111468299815518974518616699052264697037642614807529071867945808785184390687130053112837391534835800309492904) (2683234174983739009498612600675673548898224697640890246165461037960580840286380615990876511497677601032278778858694012751252759824521883705) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2185040031559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (11844392093710416997225591672216341002036683682853179911778251040648833244964290585378971056038297559019753199868862116411154906553048775904766318881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (25880470874238179641024856842902041326565740997657212581595454489669151185413301878504513500260869255873154196945849713504449448834311393210616916186260497565479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (13983223993 : Int) * (55884037378984798253603622742002958647219737895234794259753329418529153100616734911845198851046747504119127072679512103201 : Int) * (25880470874238179641024856842902041326565740997657212581595454489669151185413301878504513500260869255873154196945849713504449448834311393210616916186260497565479 : Int) = (781439012303529064922054676237696220232789861679818495461401430186809592406514270716634524475812912864211444012908008441014115301593 : Int) * 2185040031559 * 11844392093710416997225591672216341002036683682853179911778251040648833244964290585378971056038297559019753199868862116411154906553048775904766318881 := rfl
  have hBridge32 : ((-q11EdgeS001G014082P06LogY) * q11EdgeS001G014082P06LogP6) = N3.frac (781439012303529064922054676237696220232789861679818495461401430186809592406514270716634524475812912864211444012908008441014115301593) (25880470874238179641024856842902041326565740997657212581595454489669151185413301878504513500260869255873154196945849713504449448834311393210616916186260497565479) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2185040031559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2185040031559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4774399939515355715970481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-13983223993 : Int) * (-13983223993 : Int) * (4774399939515355715970481 : Int) = (195530553238410864049 : Int) * 2185040031559 * 2185040031559 := rfl
  have hBridge37 : (q11EdgeS001G014082P06LogY * q11EdgeS001G014082P06LogY) = N3.frac (195530553238410864049) (4774399939515355715970481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G014082P06LogY ^ 2) = (q11EdgeS001G014082P06LogY * q11EdgeS001G014082P06LogY) := pow_two q11EdgeS001G014082P06LogY
  have hBridge39 : (q11EdgeS001G014082P06LogY ^ 2) = N3.frac (195530553238410864049) (4774399939515355715970481) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4774399939515355715970481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4774399939515355715970481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4774399939515355715970481 - (195530553238410864049 : Int) * 1) * (4774399939515355715970481 : Int) = (4774204408962117305106432 : Int) * 1 * 4774399939515355715970481 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G014082P06LogY ^ 2)) = N3.frac (4774204408962117305106432) (4774399939515355715970481) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (25880470874238179641024856842902041326565740997657212581595454489669151185413301878504513500260869255873154196945849713504449448834311393210616916186260497565479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4774399939515355715970481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (25879410966636759880554879843200380408846433222409018922873491347968637508162831116591083667536600323560118691813729826176816743102539687875145400075599046770688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4774204408962117305106432 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (781439012303529064922054676237696220232789861679818495461401430186809592406514270716634524475812912864211444012908008441014115301593 : Int) * 4774399939515355715970481 * (25879410966636759880554879843200380408846433222409018922873491347968637508162831116591083667536600323560118691813729826176816743102539687875145400075599046770688 : Int) = (781439012303529064922054676237696220232789861679818495461401430186809592406514270716634524475812912864211444012908008441014115301593 : Int) * 25880470874238179641024856842902041326565740997657212581595454489669151185413301878504513500260869255873154196945849713504449448834311393210616916186260497565479 * (4774204408962117305106432 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G014082P06LogY) * q11EdgeS001G014082P06LogP6) / ((1 : Rat) - (q11EdgeS001G014082P06LogY ^ 2))) = N3.frac (781439012303529064922054676237696220232789861679818495461401430186809592406514270716634524475812912864211444012908008441014115301593) (25879410966636759880554879843200380408846433222409018922873491347968637508162831116591083667536600323560118691813729826176816743102539687875145400075599046770688) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (25879410966636759880554879843200380408846433222409018922873491347968637508162831116591083667536600323560118691813729826176816743102539687875145400075599046770688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (12939705483318379940277439921600190204423216611204509461436745673984318754081415558295541833768300161780059345906864913088408371551269843937572700037799523385344 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (781439012303529064922054676237696220232789861679818495461401430186809592406514270716634524475812912864211444012908008441014115301593 : Int) * (12939705483318379940277439921600190204423216611204509461436745673984318754081415558295541833768300161780059345906864913088408371551269843937572700037799523385344 : Int) = (781439012303529064922054676237696220232789861679818495461401430186809592406514270716634524475812912864211444012908008441014115301593 : Int) * 1 * 25879410966636759880554879843200380408846433222409018922873491347968637508162831116591083667536600323560118691813729826176816743102539687875145400075599046770688 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G014082P06LogY) * q11EdgeS001G014082P06LogP6) / ((1 : Rat) - (q11EdgeS001G014082P06LogY ^ 2)))) = N3.frac (781439012303529064922054676237696220232789861679818495461401430186809592406514270716634524475812912864211444012908008441014115301593) (12939705483318379940277439921600190204423216611204509461436745673984318754081415558295541833768300161780059345906864913088408371551269843937572700037799523385344) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS001G014082P06LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS001G014082P06LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS001G014082P06LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G014082P06LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((135691050473 : Int) * 1099511627776 - (1085528403783 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS001G014082P06LogUp - q11EdgeS001G014082P06LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1085528403783 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1085528403783 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (1085528403783 : Int) = (1 : Int) * 1099511627776 * (1085528403783 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G014082P06LogUp - q11EdgeS001G014082P06LogDown) / q11EdgeS001G014082P06LogDown) = N3.frac (1) (1085528403783) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (2683234174983739009498612600675673548898224697640890246165461037960580840286380615990876511497677601032278778858694012751252759824521883705 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (12939705483318379940277439921600190204423216611204509461436745673984318754081415558295541833768300161780059345906864913088408371551269843937572700037799523385344 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (79075977953612321857251021743112273471475212624027557819891223563237503497164206189583866761917389877544807113875285579984717826146649046285166500230997087354880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-34343331166653316309565478273111468299815518974518616699052264697037642614807529071867945808785184390687130053112837391534835800309492904 : Int) * 12939705483318379940277439921600190204423216611204509461436745673984318754081415558295541833768300161780059345906864913088408371551269843937572700037799523385344 - (781439012303529064922054676237696220232789861679818495461401430186809592406514270716634524475812912864211444012908008441014115301593 : Int) * 2683234174983739009498612600675673548898224697640890246165461037960580840286380615990876511497677601032278778858694012751252759824521883705) * (79075977953612321857251021743112273471475212624027557819891223563237503497164206189583866761917389877544807113875285579984717826146649046285166500230997087354880 : Int) = (-1012111623915323201008543356108287354638561872694838196944587469479987576256401794479224659890511007389950090099539228623843588251992283347947977229726035909479 : Int) * 2683234174983739009498612600675673548898224697640890246165461037960580840286380615990876511497677601032278778858694012751252759824521883705 * 12939705483318379940277439921600190204423216611204509461436745673984318754081415558295541833768300161780059345906864913088408371551269843937572700037799523385344 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G014082P06LogY * q11EdgeS001G014082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS001G014082P06LogY) * q11EdgeS001G014082P06LogP6) / ((1 : Rat) - (q11EdgeS001G014082P06LogY ^ 2))))) = N3.frac (-1012111623915323201008543356108287354638561872694838196944587469479987576256401794479224659890511007389950090099539228623843588251992283347947977229726035909479) (79075977953612321857251021743112273471475212624027557819891223563237503497164206189583866761917389877544807113875285579984717826146649046285166500230997087354880) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G014082P06LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (79075977953612321857251021743112273471475212624027557819891223563237503497164206189583866761917389877544807113875285579984717826146649046285166500230997087354880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (7541272921906692682004072355567195269725343000796085149754640919040441846577091807325731922332514751200180732142952497480842383017220406178013467810725888000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-1012111623915323201008543356108287354638561872694838196944587469479987576256401794479224659890511007389950090099539228623843588251992283347947977229726035909479 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 79075977953612321857251021743112273471475212624027557819891223563237503497164206189583866761917389877544807113875285579984717826146649046285166500230997087354880) * (7541272921906692682004072355567195269725343000796085149754640919040441846577091807325731922332514751200180732142952497480842383017220406178013467810725888000000000000000000000 : Int) = (5130689577546258111027210898634994974183052907476975670281118145210408094257626617884407899523924256864920905275526485681315188796145333750479285361834950844571914414573102921 : Int) * 79075977953612321857251021743112273471475212624027557819891223563237503497164206189583866761917389877544807113875285579984717826146649046285166500230997087354880 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G014082P06LogY * q11EdgeS001G014082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS001G014082P06LogY) * q11EdgeS001G014082P06LogP6) / ((1 : Rat) - (q11EdgeS001G014082P06LogY ^ 2))))) + ((q11EdgeS001G014082P06LogK : Rat) * L2.lo)) = N3.frac (5130689577546258111027210898634994974183052907476975670281118145210408094257626617884407899523924256864920905275526485681315188796145333750479285361834950844571914414573102921) (7541272921906692682004072355567195269725343000796085149754640919040441846577091807325731922332514751200180732142952497480842383017220406178013467810725888000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (2683234174983739009498612600675673548898224697640890246165461037960580840286380615990876511497677601032278778858694012751252759824521883705 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (12939705483318379940277439921600190204423216611204509461436745673984318754081415558295541833768300161780059345906864913088408371551269843937572700037799523385344 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (711683801582510896715259195688010461243276913616248020379021012069137531474477855706254800857256508897903264024877570219862460435319841416566498502078973786193920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-34343331166653316309565478273111468299815518974518616699052264697037642614807529071867945808785184390687130053112837391534835800309492904 : Int) * 12939705483318379940277439921600190204423216611204509461436745673984318754081415558295541833768300161780059345906864913088408371551269843937572700037799523385344 + (781439012303529064922054676237696220232789861679818495461401430186809592406514270716634524475812912864211444012908008441014115301593 : Int) * 2683234174983739009498612600675673548898224697640890246165461037960580840286380615990876511497677601032278778858694012751252759824521883705) * (711683801582510896715259195688010461243276913616248020379021012069137531474477855706254800857256508897903264024877570219862460435319841416566498502078973786193920 : Int) = (-9109004615237908809076890119016294838358859712827529386354702999713003401527581649558864618465543901792981032066055365275171879204671708711650866555981640010081 : Int) * 2683234174983739009498612600675673548898224697640890246165461037960580840286380615990876511497677601032278778858694012751252759824521883705 * 12939705483318379940277439921600190204423216611204509461436745673984318754081415558295541833768300161780059345906864913088408371551269843937572700037799523385344 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G014082P06LogY * q11EdgeS001G014082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS001G014082P06LogY) * q11EdgeS001G014082P06LogP6) / ((1 : Rat) - (q11EdgeS001G014082P06LogY ^ 2))))) = N3.frac (-9109004615237908809076890119016294838358859712827529386354702999713003401527581649558864618465543901792981032066055365275171879204671708711650866555981640010081) (711683801582510896715259195688010461243276913616248020379021012069137531474477855706254800857256508897903264024877570219862460435319841416566498502078973786193920) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (711683801582510896715259195688010461243276913616248020379021012069137531474477855706254800857256508897903264024877570219862460435319841416566498502078973786193920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1085528403783 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (711683801582510896715259195688010461243276913616248020379021012069137531474477855706254800857256508897903264024877570219862460435319841416566498502078973786193920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-9109004615237908809076890119016294838358859712827529386354702999713003401527581649558864618465543901792981032066055365275171879204671708711650866555981640010081 : Int) * 1085528403783 + (1 : Int) * 711683801582510896715259195688010461243276913616248020379021012069137531474477855706254800857256508897903264024877570219862460435319841416566498502078973786193920) * (711683801582510896715259195688010461243276913616248020379021012069137531474477855706254800857256508897903264024877570219862460435319841416566498502078973786193920 : Int) = (-9109004614582298325645653830868612734762740934784357437763649519344303977510349479108705456445183411054799725676131912372606503771419437125456992672999791167841 : Int) * 711683801582510896715259195688010461243276913616248020379021012069137531474477855706254800857256508897903264024877570219862460435319841416566498502078973786193920 * 1085528403783 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G014082P06LogY * q11EdgeS001G014082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS001G014082P06LogY) * q11EdgeS001G014082P06LogP6) / ((1 : Rat) - (q11EdgeS001G014082P06LogY ^ 2))))) + ((q11EdgeS001G014082P06LogUp - q11EdgeS001G014082P06LogDown) / q11EdgeS001G014082P06LogDown)) = N3.frac (-9109004614582298325645653830868612734762740934784357437763649519344303977510349479108705456445183411054799725676131912372606503771419437125456992672999791167841) (711683801582510896715259195688010461243276913616248020379021012069137531474477855706254800857256508897903264024877570219862460435319841416566498502078973786193920) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G014082P06LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (711683801582510896715259195688010461243276913616248020379021012069137531474477855706254800857256508897903264024877570219862460435319841416566498502078973786193920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (67871456297160234138036651200104757427528087007164766347791768271363976619193826265931587300992632760801626589286572477327581447154983655602121210296532992000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-9109004614582298325645653830868612734762740934784357437763649519344303977510349479108705456445183411054799725676131912372606503771419437125456992672999791167841 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 711683801582510896715259195688010461243276913616248020379021012069137531474477855706254800857256508897903264024877570219862460435319841416566498502078973786193920) * (67871456297160234138036651200104757427528087007164766347791768271363976619193826265931587300992632760801626589286572477327581447154983655602121210296532992000000000000000000000 : Int) = (46176206197978846887274275088112492414293935280905642360271773456619761584774202885246461372628378834928152386798297794019628242603398202578808622771385618300041396534716178031 : Int) * 711683801582510896715259195688010461243276913616248020379021012069137531474477855706254800857256508897903264024877570219862460435319841416566498502078973786193920 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G014082P06LogY * q11EdgeS001G014082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS001G014082P06LogY) * q11EdgeS001G014082P06LogP6) / ((1 : Rat) - (q11EdgeS001G014082P06LogY ^ 2))))) + ((q11EdgeS001G014082P06LogUp - q11EdgeS001G014082P06LogDown) / q11EdgeS001G014082P06LogDown)) + ((q11EdgeS001G014082P06LogK : Rat) * L2.hi)) = N3.frac (46176206197978846887274275088112492414293935280905642360271773456619761584774202885246461372628378834928152386798297794019628242603398202578808622771385618300041396534716178031) (67871456297160234138036651200104757427528087007164766347791768271363976619193826265931587300992632760801626589286572477327581447154983655602121210296532992000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (7541272921906692682004072355567195269725343000796085149754640919040441846577091807325731922332514751200180732142952497480842383017220406178013467810725888000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (748050482649 : Int) * 7541272921906692682004072355567195269725343000796085149754640919040441846577091807325731922332514751200180732142952497480842383017220406178013467810725888000000000000000000000 ≤ (5130689577546258111027210898634994974183052907476975670281118145210408094257626617884407899523924256864920905275526485681315188796145333750479285361834950844571914414573102921 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1108089476908988421852296872315028680553552968680295941778284452238745875713404557478773619672978417419828242439518374635468026381474060524630051925094279859830488815890333696 rfl
  have hInt115 : (5130689577546258111027210898634994974183052907476975670281118145210408094257626617884407899523924256864920905275526485681315188796145333750479285361834950844571914414573102921 : Int) * 1099511627776 < ((748050482649 : Int)+1) * 7541272921906692682004072355567195269725343000796085149754640919040441846577091807325731922332514751200180732142952497480842383017220406178013467810725888000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6433183444997704260151775483252166589171790032115789207976356466801695970863687249846958302659536333780352489703434122845374356635746345653383415885631608140169511184109666303 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G014082P06LogY * q11EdgeS001G014082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS001G014082P06LogY) * q11EdgeS001G014082P06LogP6) / ((1 : Rat) - (q11EdgeS001G014082P06LogY ^ 2))))) + ((q11EdgeS001G014082P06LogK : Rat) * L2.lo))) = N3.frac (748050482649) 1099511627776 := root129_rdn_cert (748050482649 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (67871456297160234138036651200104757427528087007164766347791768271363976619193826265931587300992632760801626589286572477327581447154983655602121210296532992000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((748050482651 : Int)-1) * 67871456297160234138036651200104757427528087007164766347791768271363976619193826265931587300992632760801626589286572477327581447154983655602121210296532992000000000000000000000 < (46176206197978846887274275088112492414293935280905642360271773456619761584774202885246461372628378834928152386798297794019628242603398202578808622771385618300041396534716178031 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10847090897085328272906837617219068292561168465206249943525298952860239639841346374386343511980463795882119659407923417773596780510322020027287204826141072070070601026220589055 rfl
  have hInt119 : (46176206197978846887274275088112492414293935280905642360271773456619761584774202885246461372628378834928152386798297794019628242603398202578808622771385618300041396534716178031 : Int) * 1099511627776 ≤ (748050482651 : Int) * 67871456297160234138036651200104757427528087007164766347791768271363976619193826265931587300992632760801626589286572477327581447154983655602121210296532992000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 57024365400074905865129813582885689134966918541958516404266469318503736979352479891545243789012168964919506929878649059553984666644661635574834005470391919929929398973779410944 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G014082P06LogY * q11EdgeS001G014082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS001G014082P06LogY) * q11EdgeS001G014082P06LogP6) / ((1 : Rat) - (q11EdgeS001G014082P06LogY ^ 2))))) + ((q11EdgeS001G014082P06LogUp - q11EdgeS001G014082P06LogDown) / q11EdgeS001G014082P06LogDown)) + ((q11EdgeS001G014082P06LogK : Rat) * L2.hi))) = N3.frac (748050482651) 1099511627776 := root129_rup_cert (748050482651 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G014082P06LogPositive.lo = N3.frac (748050482649) (1099511627776) := rfl
  have hBridge122 : q11EdgeS001G014082P06LogPositive.hi = N3.frac (748050482651) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (748050482649 : Int) * 1099511627776 = (748050482649 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G014082P06LogY * q11EdgeS001G014082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS001G014082P06LogY) * q11EdgeS001G014082P06LogP6) / ((1 : Rat) - (q11EdgeS001G014082P06LogY ^ 2))))) + ((q11EdgeS001G014082P06LogK : Rat) * L2.lo))) = q11EdgeS001G014082P06LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (748050482651 : Int) * 1099511627776 = (748050482651 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G014082P06LogY * q11EdgeS001G014082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS001G014082P06LogY) * q11EdgeS001G014082P06LogP6) / ((1 : Rat) - (q11EdgeS001G014082P06LogY ^ 2))))) + ((q11EdgeS001G014082P06LogUp - q11EdgeS001G014082P06LogDown) / q11EdgeS001G014082P06LogDown)) + ((q11EdgeS001G014082P06LogK : Rat) * L2.hi))) = q11EdgeS001G014082P06LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G014082P06LogValue : QI := ⟨((748050482649 : Rat) / 1099511627776), ((748050482651 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G014082P06LogValue_exact : logI q11EdgeS001G014082P06LogArgument = q11EdgeS001G014082P06LogValue := by
  refine q11LogI082_exact q11EdgeS001G014082P06LogArgument q11EdgeS001G014082P06LogK q11EdgeS001G014082P06LogPositive q11EdgeS001G014082P06LogValue q11EdgeS001G014082P06LogK_exact q11EdgeS001G014082P06LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G014082P06LogArgument = N3.frac (309606117437304122914149674825829007521) (156797152873339593881901886338025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (156797152873339593881901886338025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 156797152873339593881901886338024999999 rfl
  have hInt7 : (0 : Int) * 156797152873339593881901886338025000000 < (309606117437304122914149674825829007521 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 309606117437304122914149674825829007520 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G014082P06LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G014082P06LogPositive.lo = N3.frac (748050482649) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G014082P06LogPositive.hi = N3.frac (748050482651) (1099511627776) := rfl
  have hBridge11 : q11EdgeS001G014082P06LogValue.lo = N3.frac (748050482649) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G014082P06LogValue.hi = N3.frac (748050482651) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (748050482649 : Int) * 1099511627776 = (748050482649 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G014082P06LogPositive.lo = q11EdgeS001G014082P06LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (748050482651 : Int) * 1099511627776 = (748050482651 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS001G014082P06LogPositive.hi = q11EdgeS001G014082P06LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G014082P06AtanMagnitude : Rat := ((5851616196675640987 : Rat) / 399083452500000000)
def q11EdgeS001G014082P06AtanReduced : Rat := ((399083452500000000 : Rat) / 5851616196675640987)
def q11EdgeS001G014082P06AtanRatio : Rat := ((399083452500000000 : Rat) / 5851616196675640987)
def q11EdgeS001G014082P06AtanDown : Rat := ((37493649765 : Rat) / 549755813888)
def q11EdgeS001G014082P06AtanUp : Rat := ((74987299531 : Rat) / 1099511627776)
def q11EdgeS001G014082P06AtanIndex : Nat := 0
theorem q11EdgeS001G014082P06AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G014082P06AtanArgument = q11EdgeS001G014082P06AtanMagnitude := by
  have hBridge1 : q11EdgeS001G014082P06AtanArgument = N3.frac (5851616196675640987) (399083452500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (399083452500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 399083452499999999 rfl
  have hInt5 : (0 : Int) * 399083452500000000 ≤ (5851616196675640987 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5851616196675640987 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G014082P06AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G014082P06AtanMagnitude = N3.frac (5851616196675640987) (399083452500000000) := rfl
  have hInt8 : (399083452500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (399083452500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5851616196675640987 : Int) * 399083452500000000 = (5851616196675640987 : Int) * 399083452500000000 := rfl
  have hBridge11 : q11EdgeS001G014082P06AtanArgument = q11EdgeS001G014082P06AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G014082P06AtanReduced_exact : q11AtanPArg082 q11EdgeS001G014082P06AtanMagnitude = q11EdgeS001G014082P06AtanReduced := by
  have hBridge1 : q11EdgeS001G014082P06AtanMagnitude = N3.frac (5851616196675640987) (399083452500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (399083452500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 399083452499999999 rfl
  have hInt5 : (1 : Int) * 399083452500000000 < (5851616196675640987 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5452532744175640986 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G014082P06AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (399083452500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (5851616196675640987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5851616196675640987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 399083452500000000 * (5851616196675640987 : Int) = (399083452500000000 : Int) * 1 * (5851616196675640987 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G014082P06AtanMagnitude) = N3.frac (399083452500000000) (5851616196675640987) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G014082P06AtanReduced = N3.frac (399083452500000000) (5851616196675640987) := rfl
  have hInt14 : (5851616196675640987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5851616196675640987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (399083452500000000 : Int) * 5851616196675640987 = (399083452500000000 : Int) * 5851616196675640987 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G014082P06AtanMagnitude) = q11EdgeS001G014082P06AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G014082P06AtanIndex_exact : atIdx q11EdgeS001G014082P06AtanReduced = q11EdgeS001G014082P06AtanIndex := by
  have hBridge1 : q11EdgeS001G014082P06AtanReduced = N3.frac (399083452500000000) (5851616196675640987) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (5851616196675640987 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5851616196675640986 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (399083452500000000 : Int) * 8 < (1 : Int) * 5851616196675640987 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2658948576675640986 rfl
  have hBridge13 : q11EdgeS001G014082P06AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G014082P06AtanIndex]
theorem q11EdgeS001G014082P06AtanRatio_exact : (q11EdgeS001G014082P06AtanReduced - (q11EdgeS001G014082P06AtanIndex : Rat) / 4) / (1 + q11EdgeS001G014082P06AtanReduced * ((q11EdgeS001G014082P06AtanIndex : Rat) / 4)) = q11EdgeS001G014082P06AtanRatio := by
  have hBridge1 : q11EdgeS001G014082P06AtanReduced = N3.frac (399083452500000000) (5851616196675640987) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G014082P06AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G014082P06AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G014082P06AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G014082P06AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (5851616196675640987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5851616196675640987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((399083452500000000 : Int) * 1 - (0 : Int) * 5851616196675640987) * (5851616196675640987 : Int) = (399083452500000000 : Int) * 5851616196675640987 * 1 := rfl
  have hBridge16 : (q11EdgeS001G014082P06AtanReduced - ((q11EdgeS001G014082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (399083452500000000) (5851616196675640987) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (5851616196675640987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (399083452500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5851616196675640987 * 1 := rfl
  have hBridge22 : (q11EdgeS001G014082P06AtanReduced * ((q11EdgeS001G014082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G014082P06AtanReduced * ((q11EdgeS001G014082P06AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (5851616196675640987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5851616196675640987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (399083452500000000 : Int) * 1 * (5851616196675640987 : Int) = (399083452500000000 : Int) * 5851616196675640987 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G014082P06AtanReduced - ((q11EdgeS001G014082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G014082P06AtanReduced * ((q11EdgeS001G014082P06AtanIndex : Rat) / (4 : Rat))))) = N3.frac (399083452500000000) (5851616196675640987) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G014082P06AtanRatio = N3.frac (399083452500000000) (5851616196675640987) := rfl
  have hInt35 : (5851616196675640987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (5851616196675640987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (399083452500000000 : Int) * 5851616196675640987 = (399083452500000000 : Int) * 5851616196675640987 := rfl
  have hBridge38 : ((q11EdgeS001G014082P06AtanReduced - ((q11EdgeS001G014082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G014082P06AtanReduced * ((q11EdgeS001G014082P06AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G014082P06AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G014082P06AtanDown_exact : rdn q11EdgeS001G014082P06AtanRatio = q11EdgeS001G014082P06AtanDown := by
  have hBridge1 : q11EdgeS001G014082P06AtanRatio = N3.frac (399083452500000000) (5851616196675640987) := rfl
  have hInt2 : 0 < (5851616196675640987 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (74987299530 : Int) * 5851616196675640987 ≤ (399083452500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2025295693086163890 rfl
  have hInt4 : (399083452500000000 : Int) * 1099511627776 < ((74987299530 : Int)+1) * 5851616196675640987 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3826320503589477096 rfl
  have hBridge5 : (rdn q11EdgeS001G014082P06AtanRatio) = N3.frac (74987299530) 1099511627776 := root129_rdn_cert (74987299530 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G014082P06AtanDown = N3.frac (37493649765) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (74987299530 : Int) * 549755813888 = (37493649765 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G014082P06AtanRatio) = q11EdgeS001G014082P06AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G014082P06AtanUp_exact : rup q11EdgeS001G014082P06AtanRatio = q11EdgeS001G014082P06AtanUp := by
  have hBridge1 : q11EdgeS001G014082P06AtanRatio = N3.frac (399083452500000000) (5851616196675640987) := rfl
  have hInt2 : 0 < (5851616196675640987 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((74987299531 : Int)-1) * 5851616196675640987 < (399083452500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2025295693086163889 rfl
  have hInt4 : (399083452500000000 : Int) * 1099511627776 ≤ (74987299531 : Int) * 5851616196675640987 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3826320503589477097 rfl
  have hBridge5 : (rup q11EdgeS001G014082P06AtanRatio) = N3.frac (74987299531) 1099511627776 := root129_rup_cert (74987299531 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G014082P06AtanUp = N3.frac (74987299531) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (74987299531 : Int) * 1099511627776 = (74987299531 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G014082P06AtanRatio) = q11EdgeS001G014082P06AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G014082P06AtanH0 : Rat := ((17624806410800317774615871913603316457450265004531100219139339316587331620707593781713829092790475823172120055952221043 : Rat) / (7 * 2 ^ 390))
def q11EdgeS001G014082P06AtanH1 : Rat := ((58243436563723362523581704592931484683189561730603068984604881001830397166165437911911811511167 : Rat) / (21 * 2 ^ 312))
def q11EdgeS001G014082P06AtanH2 : Rat := ((192609167626997446495605505975863585130492962867013879702215185742511663 : Rat) / (35 * 2 ^ 234))
def q11EdgeS001G014082P06AtanH3 : Rat := ((91014656207367019749147703817958261954161101861 : Rat) / (7 * 2 ^ 156))
def q11EdgeS001G014082P06AtanH4 : Rat := ((301081276362356897222269 : Rat) / (9 * 2 ^ 78))
def q11EdgeS001G014082P06AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G014082P06AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G014082P06AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G014082P06AtanP1 : Rat := ((1405773772700484555225 : Rat) / (1 * 2 ^ 78))
def q11EdgeS001G014082P06AtanP2 : Rat := ((1976199900012553615343459729508766074800625 : Rat) / (1 * 2 ^ 156))
def q11EdgeS001G014082P06AtanP3 : Rat := ((2778089989050967851189595550641966916275755565852784883677015625 : Rat) / (1 * 2 ^ 234))
def q11EdgeS001G014082P06AtanP4 : Rat := ((3905366044809626906772924759476692679831254252525451253628425701929285152633500390625 : Rat) / (1 * 2 ^ 312))
def q11EdgeS001G014082P06AtanP5 : Rat := ((5490061158588398835536155710190767754825591789649353597949541239813205311514085312237053446061816884765625 : Rat) / (1 * 2 ^ 390))
def q11EdgeS001G014082P06AtanP6 : Rat := ((7717783987265206675303912002249666383336467322907878876971237268130204073540938925230832002300996500199427320567943906494140625 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS001G014082P06AtanH6_exact : hsum (-q11EdgeS001G014082P06AtanDown ^ 2) 6 0 = q11EdgeS001G014082P06AtanH6 := by
  have hBridge1 : q11EdgeS001G014082P06AtanDown = N3.frac (37493649765) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (37493649765 : Int) * (37493649765 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1405773772700484555225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G014082P06AtanDown * q11EdgeS001G014082P06AtanDown) = N3.frac (1405773772700484555225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G014082P06AtanDown ^ 2) = (q11EdgeS001G014082P06AtanDown * q11EdgeS001G014082P06AtanDown) := pow_two q11EdgeS001G014082P06AtanDown
  have hBridge8 : (q11EdgeS001G014082P06AtanDown ^ 2) = N3.frac (1405773772700484555225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G014082P06AtanDown ^ 2)) = N3.frac (-1405773772700484555225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1405773772700484555225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G014082P06AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G014082P06AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G014082P06AtanH5_exact : hsum (-q11EdgeS001G014082P06AtanDown ^ 2) 5 1 = q11EdgeS001G014082P06AtanH5 := by
  have hBridge1 : q11EdgeS001G014082P06AtanDown = N3.frac (37493649765) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (37493649765 : Int) * (37493649765 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1405773772700484555225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G014082P06AtanDown * q11EdgeS001G014082P06AtanDown) = N3.frac (1405773772700484555225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G014082P06AtanDown ^ 2) = (q11EdgeS001G014082P06AtanDown * q11EdgeS001G014082P06AtanDown) := pow_two q11EdgeS001G014082P06AtanDown
  have hBridge8 : (q11EdgeS001G014082P06AtanDown ^ 2) = N3.frac (1405773772700484555225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G014082P06AtanDown ^ 2)) = N3.frac (-1405773772700484555225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1405773772700484555225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G014082P06AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G014082P06AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1405773772700484555225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G014082P06AtanDown ^ 2)) * q11EdgeS001G014082P06AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G014082P06AtanDown ^ 2)) * q11EdgeS001G014082P06AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G014082P06AtanDown ^ 2)) * q11EdgeS001G014082P06AtanH6)) = q11EdgeS001G014082P06AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G014082P06AtanDown ^ 2) 5 0 q11EdgeS001G014082P06AtanH6 q11EdgeS001G014082P06AtanH5 q11EdgeS001G014082P06AtanH6_exact hBridge33
private theorem root158SharedFracBridge_92970c1e2981c6ef : q11EdgeS001G014082P06AtanH4 = N3.frac (301081276362356897222269) (((9 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G014082P06AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G014082P06AtanH4_exact : hsum (-q11EdgeS001G014082P06AtanDown ^ 2) 4 2 = q11EdgeS001G014082P06AtanH4 := by
  have hBridge1 : q11EdgeS001G014082P06AtanDown = N3.frac (37493649765) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (37493649765 : Int) * (37493649765 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1405773772700484555225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G014082P06AtanDown * q11EdgeS001G014082P06AtanDown) = N3.frac (1405773772700484555225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G014082P06AtanDown ^ 2) = (q11EdgeS001G014082P06AtanDown * q11EdgeS001G014082P06AtanDown) := pow_two q11EdgeS001G014082P06AtanDown
  have hBridge8 : (q11EdgeS001G014082P06AtanDown ^ 2) = N3.frac (1405773772700484555225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G014082P06AtanDown ^ 2)) = N3.frac (-1405773772700484555225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1405773772700484555225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G014082P06AtanH4 = N3.frac (301081276362356897222269) (((9 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_92970c1e2981c6ef
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G014082P06AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-1405773772700484555225 : Int) * (1 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (-127797615700044050475 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G014082P06AtanDown ^ 2)) * q11EdgeS001G014082P06AtanH5) = N3.frac (-127797615700044050475) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 78 : Nat) : Int) + (-127797615700044050475 : Int) * 9) * (((9 * 2 ^ 78 : Nat) : Int) : Int) = (301081276362356897222269 : Int) * 9 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G014082P06AtanDown ^ 2)) * q11EdgeS001G014082P06AtanH5)) = N3.frac (301081276362356897222269) (((9 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (301081276362356897222269 : Int) * ((9 * 2 ^ 78 : Nat) : Int) = (301081276362356897222269 : Int) * ((9 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G014082P06AtanDown ^ 2)) * q11EdgeS001G014082P06AtanH5)) = q11EdgeS001G014082P06AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G014082P06AtanDown ^ 2) 4 1 q11EdgeS001G014082P06AtanH5 q11EdgeS001G014082P06AtanH4 q11EdgeS001G014082P06AtanH5_exact hBridge33
private theorem root158SharedFracBridge_5396edda97f81a1b : q11EdgeS001G014082P06AtanH3 = N3.frac (91014656207367019749147703817958261954161101861) (((7 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G014082P06AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G014082P06AtanH3_exact : hsum (-q11EdgeS001G014082P06AtanDown ^ 2) 3 3 = q11EdgeS001G014082P06AtanH3 := by
  have hBridge1 : q11EdgeS001G014082P06AtanDown = N3.frac (37493649765) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (37493649765 : Int) * (37493649765 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1405773772700484555225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G014082P06AtanDown * q11EdgeS001G014082P06AtanDown) = N3.frac (1405773772700484555225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G014082P06AtanDown ^ 2) = (q11EdgeS001G014082P06AtanDown * q11EdgeS001G014082P06AtanDown) := pow_two q11EdgeS001G014082P06AtanDown
  have hBridge8 : (q11EdgeS001G014082P06AtanDown ^ 2) = N3.frac (1405773772700484555225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G014082P06AtanDown ^ 2)) = N3.frac (-1405773772700484555225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1405773772700484555225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G014082P06AtanH3 = N3.frac (91014656207367019749147703817958261954161101861) (((7 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_5396edda97f81a1b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G014082P06AtanH4 = N3.frac (301081276362356897222269) (((9 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_92970c1e2981c6ef
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-1405773772700484555225 : Int) * (301081276362356897222269 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (-47028017973487519797514032401346682047811725 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((9 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G014082P06AtanDown ^ 2)) * q11EdgeS001G014082P06AtanH4) = N3.frac (-47028017973487519797514032401346682047811725) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((7 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 156 : Nat) : Int) + (-47028017973487519797514032401346682047811725 : Int) * 7) * (((7 * 2 ^ 156 : Nat) : Int) : Int) = (91014656207367019749147703817958261954161101861 : Int) * 7 * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G014082P06AtanDown ^ 2)) * q11EdgeS001G014082P06AtanH4)) = N3.frac (91014656207367019749147703817958261954161101861) (((7 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((7 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt31 : (((7 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt32 : (91014656207367019749147703817958261954161101861 : Int) * ((7 * 2 ^ 156 : Nat) : Int) = (91014656207367019749147703817958261954161101861 : Int) * ((7 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G014082P06AtanDown ^ 2)) * q11EdgeS001G014082P06AtanH4)) = q11EdgeS001G014082P06AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G014082P06AtanDown ^ 2) 3 2 q11EdgeS001G014082P06AtanH4 q11EdgeS001G014082P06AtanH3 q11EdgeS001G014082P06AtanH4_exact hBridge33
private theorem root158SharedFracBridge_a16e3ad9969c040e : q11EdgeS001G014082P06AtanH2 = N3.frac (192609167626997446495605505975863585130492962867013879702215185742511663) (((35 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G014082P06AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G014082P06AtanH2_exact : hsum (-q11EdgeS001G014082P06AtanDown ^ 2) 2 4 = q11EdgeS001G014082P06AtanH2 := by
  have hBridge1 : q11EdgeS001G014082P06AtanDown = N3.frac (37493649765) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (37493649765 : Int) * (37493649765 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1405773772700484555225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G014082P06AtanDown * q11EdgeS001G014082P06AtanDown) = N3.frac (1405773772700484555225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G014082P06AtanDown ^ 2) = (q11EdgeS001G014082P06AtanDown * q11EdgeS001G014082P06AtanDown) := pow_two q11EdgeS001G014082P06AtanDown
  have hBridge8 : (q11EdgeS001G014082P06AtanDown ^ 2) = N3.frac (1405773772700484555225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G014082P06AtanDown ^ 2)) = N3.frac (-1405773772700484555225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1405773772700484555225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G014082P06AtanH2 = N3.frac (192609167626997446495605505975863585130492962867013879702215185742511663) (((35 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_a16e3ad9969c040e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G014082P06AtanH3 = N3.frac (91014656207367019749147703817958261954161101861) (((7 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_5396edda97f81a1b
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((7 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt22 : (((7 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt23 : (-1405773772700484555225 : Int) * (91014656207367019749147703817958261954161101861 : Int) * (((7 * 2 ^ 234 : Nat) : Int) : Int) = (-127946016627667910513531633578625507627617670751388768467098504773725 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((7 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G014082P06AtanDown ^ 2)) * q11EdgeS001G014082P06AtanH3) = N3.frac (-127946016627667910513531633578625507627617670751388768467098504773725) (((7 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((7 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt27 : (((35 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt28 : ((1 : Int) * ((7 * 2 ^ 234 : Nat) : Int) + (-127946016627667910513531633578625507627617670751388768467098504773725 : Int) * 5) * (((35 * 2 ^ 234 : Nat) : Int) : Int) = (192609167626997446495605505975863585130492962867013879702215185742511663 : Int) * 5 * ((7 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G014082P06AtanDown ^ 2)) * q11EdgeS001G014082P06AtanH3)) = N3.frac (192609167626997446495605505975863585130492962867013879702215185742511663) (((35 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((35 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt31 : (((35 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt32 : (192609167626997446495605505975863585130492962867013879702215185742511663 : Int) * ((35 * 2 ^ 234 : Nat) : Int) = (192609167626997446495605505975863585130492962867013879702215185742511663 : Int) * ((35 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G014082P06AtanDown ^ 2)) * q11EdgeS001G014082P06AtanH3)) = q11EdgeS001G014082P06AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G014082P06AtanDown ^ 2) 2 3 q11EdgeS001G014082P06AtanH3 q11EdgeS001G014082P06AtanH2 q11EdgeS001G014082P06AtanH3_exact hBridge33
private theorem root158SharedFracBridge_dc5639f4bb1f3000 : q11EdgeS001G014082P06AtanH1 = N3.frac (58243436563723362523581704592931484683189561730603068984604881001830397166165437911911811511167) (((21 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G014082P06AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G014082P06AtanH1_exact : hsum (-q11EdgeS001G014082P06AtanDown ^ 2) 1 5 = q11EdgeS001G014082P06AtanH1 := by
  have hBridge1 : q11EdgeS001G014082P06AtanDown = N3.frac (37493649765) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (37493649765 : Int) * (37493649765 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1405773772700484555225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G014082P06AtanDown * q11EdgeS001G014082P06AtanDown) = N3.frac (1405773772700484555225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G014082P06AtanDown ^ 2) = (q11EdgeS001G014082P06AtanDown * q11EdgeS001G014082P06AtanDown) := pow_two q11EdgeS001G014082P06AtanDown
  have hBridge8 : (q11EdgeS001G014082P06AtanDown ^ 2) = N3.frac (1405773772700484555225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G014082P06AtanDown ^ 2)) = N3.frac (-1405773772700484555225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1405773772700484555225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G014082P06AtanH1 = N3.frac (58243436563723362523581704592931484683189561730603068984604881001830397166165437911911811511167) (((21 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_dc5639f4bb1f3000
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G014082P06AtanH2 = N3.frac (192609167626997446495605505975863585130492962867013879702215185742511663) (((35 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_a16e3ad9969c040e
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((35 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt22 : (((7 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt23 : (-1405773772700484555225 : Int) * (192609167626997446495605505975863585130492962867013879702215185742511663 : Int) * (((7 * 2 ^ 312 : Nat) : Int) : Int) = (-54152983246340847302390061714068650159380017528885064544845987352807820216317375926186017835 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((35 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G014082P06AtanDown ^ 2)) * q11EdgeS001G014082P06AtanH2) = N3.frac (-54152983246340847302390061714068650159380017528885064544845987352807820216317375926186017835) (((7 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((7 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt27 : (((21 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 21 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 20)
  have hInt28 : ((1 : Int) * ((7 * 2 ^ 312 : Nat) : Int) + (-54152983246340847302390061714068650159380017528885064544845987352807820216317375926186017835 : Int) * 3) * (((21 * 2 ^ 312 : Nat) : Int) : Int) = (58243436563723362523581704592931484683189561730603068984604881001830397166165437911911811511167 : Int) * 3 * ((7 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G014082P06AtanDown ^ 2)) * q11EdgeS001G014082P06AtanH2)) = N3.frac (58243436563723362523581704592931484683189561730603068984604881001830397166165437911911811511167) (((21 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((21 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 21 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 20)
  have hInt31 : (((21 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 21 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 20)
  have hInt32 : (58243436563723362523581704592931484683189561730603068984604881001830397166165437911911811511167 : Int) * ((21 * 2 ^ 312 : Nat) : Int) = (58243436563723362523581704592931484683189561730603068984604881001830397166165437911911811511167 : Int) * ((21 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G014082P06AtanDown ^ 2)) * q11EdgeS001G014082P06AtanH2)) = q11EdgeS001G014082P06AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G014082P06AtanDown ^ 2) 1 4 q11EdgeS001G014082P06AtanH2 q11EdgeS001G014082P06AtanH1 q11EdgeS001G014082P06AtanH2_exact hBridge33
private theorem root158SharedFracBridge_815e70149d347e76 : q11EdgeS001G014082P06AtanH0 = N3.frac (17624806410800317774615871913603316457450265004531100219139339316587331620707593781713829092790475823172120055952221043) (((7 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G014082P06AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G014082P06AtanH0_exact : hsum (-q11EdgeS001G014082P06AtanDown ^ 2) 0 6 = q11EdgeS001G014082P06AtanH0 := by
  have hBridge1 : q11EdgeS001G014082P06AtanDown = N3.frac (37493649765) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (37493649765 : Int) * (37493649765 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1405773772700484555225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G014082P06AtanDown * q11EdgeS001G014082P06AtanDown) = N3.frac (1405773772700484555225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G014082P06AtanDown ^ 2) = (q11EdgeS001G014082P06AtanDown * q11EdgeS001G014082P06AtanDown) := pow_two q11EdgeS001G014082P06AtanDown
  have hBridge8 : (q11EdgeS001G014082P06AtanDown ^ 2) = N3.frac (1405773772700484555225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G014082P06AtanDown ^ 2)) = N3.frac (-1405773772700484555225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1405773772700484555225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G014082P06AtanH0 = N3.frac (17624806410800317774615871913603316457450265004531100219139339316587331620707593781713829092790475823172120055952221043) (((7 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_815e70149d347e76
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G014082P06AtanH1 = N3.frac (58243436563723362523581704592931484683189561730603068984604881001830397166165437911911811511167) (((21 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_dc5639f4bb1f3000
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((21 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 21 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 20)
  have hInt22 : (((7 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt23 : (-1405773772700484555225 : Int) * (58243436563723362523581704592931484683189561730603068984604881001830397166165437911911811511167 : Int) * (((7 * 2 ^ 390 : Nat) : Int) : Int) = (-27292365184408912485138051261022527225458188637419888101496128514751732923156572199762189397966383909249283705232525 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((21 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G014082P06AtanDown ^ 2)) * q11EdgeS001G014082P06AtanH1) = N3.frac (-27292365184408912485138051261022527225458188637419888101496128514751732923156572199762189397966383909249283705232525) (((7 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((7 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt27 : (((7 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt28 : ((1 : Int) * ((7 * 2 ^ 390 : Nat) : Int) + (-27292365184408912485138051261022527225458188637419888101496128514751732923156572199762189397966383909249283705232525 : Int) * 1) * (((7 * 2 ^ 390 : Nat) : Int) : Int) = (17624806410800317774615871913603316457450265004531100219139339316587331620707593781713829092790475823172120055952221043 : Int) * 1 * ((7 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G014082P06AtanDown ^ 2)) * q11EdgeS001G014082P06AtanH1)) = N3.frac (17624806410800317774615871913603316457450265004531100219139339316587331620707593781713829092790475823172120055952221043) (((7 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((7 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt31 : (((7 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt32 : (17624806410800317774615871913603316457450265004531100219139339316587331620707593781713829092790475823172120055952221043 : Int) * ((7 * 2 ^ 390 : Nat) : Int) = (17624806410800317774615871913603316457450265004531100219139339316587331620707593781713829092790475823172120055952221043 : Int) * ((7 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G014082P06AtanDown ^ 2)) * q11EdgeS001G014082P06AtanH1)) = q11EdgeS001G014082P06AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G014082P06AtanDown ^ 2) 0 5 q11EdgeS001G014082P06AtanH1 q11EdgeS001G014082P06AtanH0 q11EdgeS001G014082P06AtanH1_exact hBridge33
theorem q11EdgeS001G014082P06AtanP0_exact : (q11EdgeS001G014082P06AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G014082P06AtanP0 := by
  have hBridge1 : q11EdgeS001G014082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G014082P06AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_7b2a91ba2da25e9b : q11EdgeS001G014082P06AtanP1 = N3.frac (1405773772700484555225) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G014082P06AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G014082P06AtanP1_exact : (q11EdgeS001G014082P06AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G014082P06AtanP1 := by
  have hBridge1 : q11EdgeS001G014082P06AtanP1 = N3.frac (1405773772700484555225) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_7b2a91ba2da25e9b
  have hBridge2 : q11EdgeS001G014082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G014082P06AtanDown = N3.frac (37493649765) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (37493649765 : Int) * (37493649765 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1405773772700484555225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G014082P06AtanDown * q11EdgeS001G014082P06AtanDown) = N3.frac (1405773772700484555225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G014082P06AtanDown ^ 2) = (q11EdgeS001G014082P06AtanDown * q11EdgeS001G014082P06AtanDown) := pow_two q11EdgeS001G014082P06AtanDown
  have hBridge10 : (q11EdgeS001G014082P06AtanDown ^ 2) = N3.frac (1405773772700484555225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1405773772700484555225 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1405773772700484555225 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G014082P06AtanP0 * (q11EdgeS001G014082P06AtanDown ^ 2)) = N3.frac (1405773772700484555225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1405773772700484555225 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (1405773772700484555225 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G014082P06AtanP0 * (q11EdgeS001G014082P06AtanDown ^ 2)) = q11EdgeS001G014082P06AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G014082P06AtanDown ^ 2) 0 q11EdgeS001G014082P06AtanP0 q11EdgeS001G014082P06AtanP1 q11EdgeS001G014082P06AtanP0_exact hBridge19
private theorem root158SharedFracBridge_f0441330aa8c407c : q11EdgeS001G014082P06AtanP2 = N3.frac (1976199900012553615343459729508766074800625) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G014082P06AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G014082P06AtanP2_exact : (q11EdgeS001G014082P06AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G014082P06AtanP2 := by
  have hBridge1 : q11EdgeS001G014082P06AtanP2 = N3.frac (1976199900012553615343459729508766074800625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_f0441330aa8c407c
  have hBridge2 : q11EdgeS001G014082P06AtanP1 = N3.frac (1405773772700484555225) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_7b2a91ba2da25e9b
  have hBridge3 : q11EdgeS001G014082P06AtanDown = N3.frac (37493649765) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (37493649765 : Int) * (37493649765 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1405773772700484555225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G014082P06AtanDown * q11EdgeS001G014082P06AtanDown) = N3.frac (1405773772700484555225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G014082P06AtanDown ^ 2) = (q11EdgeS001G014082P06AtanDown * q11EdgeS001G014082P06AtanDown) := pow_two q11EdgeS001G014082P06AtanDown
  have hBridge10 : (q11EdgeS001G014082P06AtanDown ^ 2) = N3.frac (1405773772700484555225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1405773772700484555225 : Int) * (1405773772700484555225 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (1976199900012553615343459729508766074800625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G014082P06AtanP1 * (q11EdgeS001G014082P06AtanDown ^ 2)) = N3.frac (1976199900012553615343459729508766074800625) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1976199900012553615343459729508766074800625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (1976199900012553615343459729508766074800625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G014082P06AtanP1 * (q11EdgeS001G014082P06AtanDown ^ 2)) = q11EdgeS001G014082P06AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G014082P06AtanDown ^ 2) 1 q11EdgeS001G014082P06AtanP1 q11EdgeS001G014082P06AtanP2 q11EdgeS001G014082P06AtanP1_exact hBridge19
private theorem root158SharedFracBridge_ae64ce0bef0f3bd7 : q11EdgeS001G014082P06AtanP3 = N3.frac (2778089989050967851189595550641966916275755565852784883677015625) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G014082P06AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G014082P06AtanP3_exact : (q11EdgeS001G014082P06AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G014082P06AtanP3 := by
  have hBridge1 : q11EdgeS001G014082P06AtanP3 = N3.frac (2778089989050967851189595550641966916275755565852784883677015625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_ae64ce0bef0f3bd7
  have hBridge2 : q11EdgeS001G014082P06AtanP2 = N3.frac (1976199900012553615343459729508766074800625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_f0441330aa8c407c
  have hBridge3 : q11EdgeS001G014082P06AtanDown = N3.frac (37493649765) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (37493649765 : Int) * (37493649765 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1405773772700484555225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G014082P06AtanDown * q11EdgeS001G014082P06AtanDown) = N3.frac (1405773772700484555225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G014082P06AtanDown ^ 2) = (q11EdgeS001G014082P06AtanDown * q11EdgeS001G014082P06AtanDown) := pow_two q11EdgeS001G014082P06AtanDown
  have hBridge10 : (q11EdgeS001G014082P06AtanDown ^ 2) = N3.frac (1405773772700484555225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1976199900012553615343459729508766074800625 : Int) * (1405773772700484555225 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (2778089989050967851189595550641966916275755565852784883677015625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G014082P06AtanP2 * (q11EdgeS001G014082P06AtanDown ^ 2)) = N3.frac (2778089989050967851189595550641966916275755565852784883677015625) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2778089989050967851189595550641966916275755565852784883677015625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (2778089989050967851189595550641966916275755565852784883677015625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G014082P06AtanP2 * (q11EdgeS001G014082P06AtanDown ^ 2)) = q11EdgeS001G014082P06AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G014082P06AtanDown ^ 2) 2 q11EdgeS001G014082P06AtanP2 q11EdgeS001G014082P06AtanP3 q11EdgeS001G014082P06AtanP2_exact hBridge19
private theorem root158SharedFracBridge_7a5d2dd10bcdc204 : q11EdgeS001G014082P06AtanP4 = N3.frac (3905366044809626906772924759476692679831254252525451253628425701929285152633500390625) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G014082P06AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G014082P06AtanP4_exact : (q11EdgeS001G014082P06AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G014082P06AtanP4 := by
  have hBridge1 : q11EdgeS001G014082P06AtanP4 = N3.frac (3905366044809626906772924759476692679831254252525451253628425701929285152633500390625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_7a5d2dd10bcdc204
  have hBridge2 : q11EdgeS001G014082P06AtanP3 = N3.frac (2778089989050967851189595550641966916275755565852784883677015625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_ae64ce0bef0f3bd7
  have hBridge3 : q11EdgeS001G014082P06AtanDown = N3.frac (37493649765) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (37493649765 : Int) * (37493649765 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1405773772700484555225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G014082P06AtanDown * q11EdgeS001G014082P06AtanDown) = N3.frac (1405773772700484555225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G014082P06AtanDown ^ 2) = (q11EdgeS001G014082P06AtanDown * q11EdgeS001G014082P06AtanDown) := pow_two q11EdgeS001G014082P06AtanDown
  have hBridge10 : (q11EdgeS001G014082P06AtanDown ^ 2) = N3.frac (1405773772700484555225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2778089989050967851189595550641966916275755565852784883677015625 : Int) * (1405773772700484555225 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (3905366044809626906772924759476692679831254252525451253628425701929285152633500390625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G014082P06AtanP3 * (q11EdgeS001G014082P06AtanDown ^ 2)) = N3.frac (3905366044809626906772924759476692679831254252525451253628425701929285152633500390625) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3905366044809626906772924759476692679831254252525451253628425701929285152633500390625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (3905366044809626906772924759476692679831254252525451253628425701929285152633500390625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G014082P06AtanP3 * (q11EdgeS001G014082P06AtanDown ^ 2)) = q11EdgeS001G014082P06AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G014082P06AtanDown ^ 2) 3 q11EdgeS001G014082P06AtanP3 q11EdgeS001G014082P06AtanP4 q11EdgeS001G014082P06AtanP3_exact hBridge19
private theorem root158SharedFracBridge_319d78edca53e499 : q11EdgeS001G014082P06AtanP5 = N3.frac (5490061158588398835536155710190767754825591789649353597949541239813205311514085312237053446061816884765625) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G014082P06AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G014082P06AtanP5_exact : (q11EdgeS001G014082P06AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G014082P06AtanP5 := by
  have hBridge1 : q11EdgeS001G014082P06AtanP5 = N3.frac (5490061158588398835536155710190767754825591789649353597949541239813205311514085312237053446061816884765625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_319d78edca53e499
  have hBridge2 : q11EdgeS001G014082P06AtanP4 = N3.frac (3905366044809626906772924759476692679831254252525451253628425701929285152633500390625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_7a5d2dd10bcdc204
  have hBridge3 : q11EdgeS001G014082P06AtanDown = N3.frac (37493649765) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (37493649765 : Int) * (37493649765 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1405773772700484555225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G014082P06AtanDown * q11EdgeS001G014082P06AtanDown) = N3.frac (1405773772700484555225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G014082P06AtanDown ^ 2) = (q11EdgeS001G014082P06AtanDown * q11EdgeS001G014082P06AtanDown) := pow_two q11EdgeS001G014082P06AtanDown
  have hBridge10 : (q11EdgeS001G014082P06AtanDown ^ 2) = N3.frac (1405773772700484555225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3905366044809626906772924759476692679831254252525451253628425701929285152633500390625 : Int) * (1405773772700484555225 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (5490061158588398835536155710190767754825591789649353597949541239813205311514085312237053446061816884765625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G014082P06AtanP4 * (q11EdgeS001G014082P06AtanDown ^ 2)) = N3.frac (5490061158588398835536155710190767754825591789649353597949541239813205311514085312237053446061816884765625) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5490061158588398835536155710190767754825591789649353597949541239813205311514085312237053446061816884765625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (5490061158588398835536155710190767754825591789649353597949541239813205311514085312237053446061816884765625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G014082P06AtanP4 * (q11EdgeS001G014082P06AtanDown ^ 2)) = q11EdgeS001G014082P06AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G014082P06AtanDown ^ 2) 4 q11EdgeS001G014082P06AtanP4 q11EdgeS001G014082P06AtanP5 q11EdgeS001G014082P06AtanP4_exact hBridge19
private theorem root158SharedFracBridge_510e3a3b76e0a1e9 : q11EdgeS001G014082P06AtanP6 = N3.frac (7717783987265206675303912002249666383336467322907878876971237268130204073540938925230832002300996500199427320567943906494140625) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS001G014082P06AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G014082P06AtanP6_exact : (q11EdgeS001G014082P06AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G014082P06AtanP6 := by
  have hBridge1 : q11EdgeS001G014082P06AtanP6 = N3.frac (7717783987265206675303912002249666383336467322907878876971237268130204073540938925230832002300996500199427320567943906494140625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_510e3a3b76e0a1e9
  have hBridge2 : q11EdgeS001G014082P06AtanP5 = N3.frac (5490061158588398835536155710190767754825591789649353597949541239813205311514085312237053446061816884765625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_319d78edca53e499
  have hBridge3 : q11EdgeS001G014082P06AtanDown = N3.frac (37493649765) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (37493649765 : Int) * (37493649765 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1405773772700484555225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G014082P06AtanDown * q11EdgeS001G014082P06AtanDown) = N3.frac (1405773772700484555225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G014082P06AtanDown ^ 2) = (q11EdgeS001G014082P06AtanDown * q11EdgeS001G014082P06AtanDown) := pow_two q11EdgeS001G014082P06AtanDown
  have hBridge10 : (q11EdgeS001G014082P06AtanDown ^ 2) = N3.frac (1405773772700484555225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5490061158588398835536155710190767754825591789649353597949541239813205311514085312237053446061816884765625 : Int) * (1405773772700484555225 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (7717783987265206675303912002249666383336467322907878876971237268130204073540938925230832002300996500199427320567943906494140625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G014082P06AtanP5 * (q11EdgeS001G014082P06AtanDown ^ 2)) = N3.frac (7717783987265206675303912002249666383336467322907878876971237268130204073540938925230832002300996500199427320567943906494140625) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7717783987265206675303912002249666383336467322907878876971237268130204073540938925230832002300996500199427320567943906494140625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (7717783987265206675303912002249666383336467322907878876971237268130204073540938925230832002300996500199427320567943906494140625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G014082P06AtanP5 * (q11EdgeS001G014082P06AtanDown ^ 2)) = q11EdgeS001G014082P06AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G014082P06AtanDown ^ 2) 5 q11EdgeS001G014082P06AtanP5 q11EdgeS001G014082P06AtanP6 q11EdgeS001G014082P06AtanP5_exact hBridge19
def q11EdgeS001G014082P06AtanSeries : QI := ⟨((199720081900526454304242531194865173557294779795845994709384562268419768332678433748970232562877566113677388394394313839183252079288630542683919754573505 : Rat) / (7 * 2 ^ 507)), ((199720081903194275678785222309530637535987886814563216527855821673850079622538992968863575716139485569216499298782164769765406441500166974987381424146751 : Rat) / (7 * 2 ^ 507))⟩
def q11EdgeS001G014082P06AtanShifted : QI := ⟨((199720081900526454304242531194865173557294779795845994709384562268419768332678433748970232562877566113677388394394313839183252079288630542683919754573505 : Rat) / (7 * 2 ^ 507)), ((199720081903194275678785222309530637535987886814563216527855821673850079622538992968863575716139485569216499298782164769765406441500166974987381424146751 : Rat) / (7 * 2 ^ 507))⟩
def q11EdgeS001G014082P06AtanPositive : QI := ⟨((420318560320660501558240357543570072739097873094660258730191216186039185764596989409860619903222082122723271360146711931201265024414944409946910390850069892525553570033 : Rat) / (667572021484375 * 2 ^ 507)), ((420318560320914924832204999213610220478160391868740999279317060738241719634029982778864299422985538606699269372499455228264913887931084923407523162732967513764158287631 : Rat) / (667572021484375 * 2 ^ 507))⟩
def q11EdgeS001G014082P06AtanValue : QI := ⟨((1652237466445 : Rat) / 1099511627776), ((1652237466447 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_ba6f6cb3c5523607 : q11EdgeS001G014082P06AtanSeries.lo = N3.frac (199720081900526454304242531194865173557294779795845994709384562268419768332678433748970232562877566113677388394394313839183252079288630542683919754573505) (((7 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G014082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5c3453afb31c6925 : q11EdgeS001G014082P06AtanSeries.hi = N3.frac (199720081903194275678785222309530637535987886814563216527855821673850079622538992968863575716139485569216499298782164769765406441500166974987381424146751) (((7 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G014082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G014082P06AtanSeries_exact : atser q11EdgeS001G014082P06AtanRatio = q11EdgeS001G014082P06AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G014082P06AtanRatio q11EdgeS001G014082P06AtanDown q11EdgeS001G014082P06AtanUp q11EdgeS001G014082P06AtanH0 q11EdgeS001G014082P06AtanP6 q11EdgeS001G014082P06AtanSeries
    q11EdgeS001G014082P06AtanDown_exact q11EdgeS001G014082P06AtanUp_exact q11EdgeS001G014082P06AtanH0_exact q11EdgeS001G014082P06AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G014082P06AtanDown = N3.frac (37493649765) (549755813888) := rfl
  have hBridge5 : q11EdgeS001G014082P06AtanUp = N3.frac (74987299531) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G014082P06AtanH0 = N3.frac (17624806410800317774615871913603316457450265004531100219139339316587331620707593781713829092790475823172120055952221043) (((7 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_815e70149d347e76
  have hBridge7 : q11EdgeS001G014082P06AtanP6 = N3.frac (7717783987265206675303912002249666383336467322907878876971237268130204073540938925230832002300996500199427320567943906494140625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_510e3a3b76e0a1e9
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (37493649765 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 37493649765 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G014082P06AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((7 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt14 : (((7 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt15 : (37493649765 : Int) * (17624806410800317774615871913603316457450265004531100219139339316587331620707593781713829092790475823172120055952221043 : Int) * (((7 * 2 ^ 429 : Nat) : Int) : Int) = (660818318742473827992151708938743086398100760986325209666525138069619866822720342727470169462153787041715540690404779360105004895 : Int) * 549755813888 * ((7 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G014082P06AtanDown * q11EdgeS001G014082P06AtanH0) = N3.frac (660818318742473827992151708938743086398100760986325209666525138069619866822720342727470169462153787041715540690404779360105004895) (((7 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (37493649765 : Int) * (7717783987265206675303912002249666383336467322907878876971237268130204073540938925230832002300996500199427320567943906494140625 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (289367889780446879254184951546728883464911737957475171972201094109989267951320267451860336873827236888968080610946869716257217618408203125 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G014082P06AtanDown * q11EdgeS001G014082P06AtanP6) = N3.frac (289367889780446879254184951546728883464911737957475171972201094109989267951320267451860336873827236888968080610946869716257217618408203125) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (289367889780446879254184951546728883464911737957475171972201094109989267951320267451860336873827236888968080610946869716257217618408203125 : Int) * 1 * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (22259068444649759942629611657440683343454749073651936305553930316153020611640020573220025913371325914536006200842066901250555201416015625 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G014082P06AtanDown * q11EdgeS001G014082P06AtanP6) / (13 : Rat)) = N3.frac (22259068444649759942629611657440683343454749073651936305553930316153020611640020573220025913371325914536006200842066901250555201416015625) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((7 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt30 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt31 : (((7 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt32 : ((660818318742473827992151708938743086398100760986325209666525138069619866822720342727470169462153787041715540690404779360105004895 : Int) * ((1 * 2 ^ 507 : Nat) : Int) - (22259068444649759942629611657440683343454749073651936305553930316153020611640020573220025913371325914536006200842066901250555201416015625 : Int) * ((7 * 2 ^ 429 : Nat) : Int)) * (((7 * 2 ^ 507 : Nat) : Int) : Int) = (199720081900526454304242531194865173557294779795845994709384562268419768332678433748970232562877566113677388394394313839183252079288630542683919754573505 : Int) * ((7 * 2 ^ 429 : Nat) : Int) * ((1 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G014082P06AtanDown * q11EdgeS001G014082P06AtanH0) - ((q11EdgeS001G014082P06AtanDown * q11EdgeS001G014082P06AtanP6) / (13 : Rat))) = N3.frac (199720081900526454304242531194865173557294779795845994709384562268419768332678433748970232562877566113677388394394313839183252079288630542683919754573505) (((7 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((7 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt35 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt36 : (((7 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt37 : ((660818318742473827992151708938743086398100760986325209666525138069619866822720342727470169462153787041715540690404779360105004895 : Int) * ((1 * 2 ^ 507 : Nat) : Int) + (22259068444649759942629611657440683343454749073651936305553930316153020611640020573220025913371325914536006200842066901250555201416015625 : Int) * ((7 * 2 ^ 429 : Nat) : Int)) * (((7 * 2 ^ 507 : Nat) : Int) : Int) = (199720081900526765931200756291504370371857983965412803075871593395528046087702859891258795523165591194040175592957117343270063868225248050456739578792255 : Int) * ((7 * 2 ^ 429 : Nat) : Int) * ((1 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G014082P06AtanDown * q11EdgeS001G014082P06AtanH0) + ((q11EdgeS001G014082P06AtanDown * q11EdgeS001G014082P06AtanP6) / (13 : Rat))) = N3.frac (199720081900526765931200756291504370371857983965412803075871593395528046087702859891258795523165591194040175592957117343270063868225248050456739578792255) (((7 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((74987299531 : Int) * 549755813888 - (37493649765 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS001G014082P06AtanUp - q11EdgeS001G014082P06AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((7 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((7 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt47 : ((199720081900526765931200756291504370371857983965412803075871593395528046087702859891258795523165591194040175592957117343270063868225248050456739578792255 : Int) * 1099511627776 + (1 : Int) * ((7 * 2 ^ 507 : Nat) : Int)) * (((7 * 2 ^ 507 : Nat) : Int) : Int) = (199720081903194275678785222309530637535987886814563216527855821673850079622538992968863575716139485569216499298782164769765406441500166974987381424146751 : Int) * ((7 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G014082P06AtanDown * q11EdgeS001G014082P06AtanH0) + ((q11EdgeS001G014082P06AtanDown * q11EdgeS001G014082P06AtanP6) / (13 : Rat))) + (q11EdgeS001G014082P06AtanUp - q11EdgeS001G014082P06AtanDown)) = N3.frac (199720081903194275678785222309530637535987886814563216527855821673850079622538992968863575716139485569216499298782164769765406441500166974987381424146751) (((7 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G014082P06AtanSeries.lo = N3.frac (199720081900526454304242531194865173557294779795845994709384562268419768332678433748970232562877566113677388394394313839183252079288630542683919754573505) (((7 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ba6f6cb3c5523607
  have hBridge52 : q11EdgeS001G014082P06AtanSeries.hi = N3.frac (199720081903194275678785222309530637535987886814563216527855821673850079622538992968863575716139485569216499298782164769765406441500166974987381424146751) (((7 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5c3453afb31c6925
  have hInt53 : (((7 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt54 : (((7 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt55 : (199720081900526454304242531194865173557294779795845994709384562268419768332678433748970232562877566113677388394394313839183252079288630542683919754573505 : Int) * ((7 * 2 ^ 507 : Nat) : Int) = (199720081900526454304242531194865173557294779795845994709384562268419768332678433748970232562877566113677388394394313839183252079288630542683919754573505 : Int) * ((7 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G014082P06AtanDown * q11EdgeS001G014082P06AtanH0) - ((q11EdgeS001G014082P06AtanDown * q11EdgeS001G014082P06AtanP6) / (13 : Rat))) = q11EdgeS001G014082P06AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((7 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt58 : (((7 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt59 : (199720081903194275678785222309530637535987886814563216527855821673850079622538992968863575716139485569216499298782164769765406441500166974987381424146751 : Int) * ((7 * 2 ^ 507 : Nat) : Int) = (199720081903194275678785222309530637535987886814563216527855821673850079622538992968863575716139485569216499298782164769765406441500166974987381424146751 : Int) * ((7 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G014082P06AtanDown * q11EdgeS001G014082P06AtanH0) + ((q11EdgeS001G014082P06AtanDown * q11EdgeS001G014082P06AtanP6) / (13 : Rat))) + (q11EdgeS001G014082P06AtanUp - q11EdgeS001G014082P06AtanDown)) = q11EdgeS001G014082P06AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_83fe5d0fdab24fd4 : q11EdgeS001G014082P06AtanShifted.lo = N3.frac (199720081900526454304242531194865173557294779795845994709384562268419768332678433748970232562877566113677388394394313839183252079288630542683919754573505) (((7 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G014082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1d85955f2578fd18 : q11EdgeS001G014082P06AtanShifted.hi = N3.frac (199720081903194275678785222309530637535987886814563216527855821673850079622538992968863575716139485569216499298782164769765406441500166974987381424146751) (((7 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G014082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G014082P06AtanShifted_exact : atanS q11EdgeS001G014082P06AtanReduced = q11EdgeS001G014082P06AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G014082P06AtanReduced q11EdgeS001G014082P06AtanRatio q11EdgeS001G014082P06AtanIndex q11EdgeS001G014082P06AtanSeries q11EdgeS001G014082P06AtanShifted
    q11EdgeS001G014082P06AtanIndex_exact q11EdgeS001G014082P06AtanRatio_exact q11EdgeS001G014082P06AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G014082P06AtanSeries.lo = N3.frac (199720081900526454304242531194865173557294779795845994709384562268419768332678433748970232562877566113677388394394313839183252079288630542683919754573505) (((7 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ba6f6cb3c5523607
  have hBridge5 : q11EdgeS001G014082P06AtanSeries.hi = N3.frac (199720081903194275678785222309530637535987886814563216527855821673850079622538992968863575716139485569216499298782164769765406441500166974987381424146751) (((7 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5c3453afb31c6925
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((7 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt8 : (((7 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt9 : ((0 : Int) * ((7 * 2 ^ 507 : Nat) : Int) + (199720081900526454304242531194865173557294779795845994709384562268419768332678433748970232562877566113677388394394313839183252079288630542683919754573505 : Int) * 1) * (((7 * 2 ^ 507 : Nat) : Int) : Int) = (199720081900526454304242531194865173557294779795845994709384562268419768332678433748970232562877566113677388394394313839183252079288630542683919754573505 : Int) * 1 * ((7 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G014082P06AtanSeries.lo) = N3.frac (199720081900526454304242531194865173557294779795845994709384562268419768332678433748970232562877566113677388394394313839183252079288630542683919754573505) (((7 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((7 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt13 : (((7 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt14 : ((0 : Int) * ((7 * 2 ^ 507 : Nat) : Int) + (199720081903194275678785222309530637535987886814563216527855821673850079622538992968863575716139485569216499298782164769765406441500166974987381424146751 : Int) * 1) * (((7 * 2 ^ 507 : Nat) : Int) : Int) = (199720081903194275678785222309530637535987886814563216527855821673850079622538992968863575716139485569216499298782164769765406441500166974987381424146751 : Int) * 1 * ((7 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G014082P06AtanSeries.hi) = N3.frac (199720081903194275678785222309530637535987886814563216527855821673850079622538992968863575716139485569216499298782164769765406441500166974987381424146751) (((7 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G014082P06AtanShifted.lo = N3.frac (199720081900526454304242531194865173557294779795845994709384562268419768332678433748970232562877566113677388394394313839183252079288630542683919754573505) (((7 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_83fe5d0fdab24fd4
  have hBridge17 : q11EdgeS001G014082P06AtanShifted.hi = N3.frac (199720081903194275678785222309530637535987886814563216527855821673850079622538992968863575716139485569216499298782164769765406441500166974987381424146751) (((7 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1d85955f2578fd18
  have hInt18 : (((7 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt19 : (((7 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt20 : (199720081900526454304242531194865173557294779795845994709384562268419768332678433748970232562877566113677388394394313839183252079288630542683919754573505 : Int) * ((7 * 2 ^ 507 : Nat) : Int) = (199720081900526454304242531194865173557294779795845994709384562268419768332678433748970232562877566113677388394394313839183252079288630542683919754573505 : Int) * ((7 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G014082P06AtanSeries.lo) = q11EdgeS001G014082P06AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((7 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt23 : (((7 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt24 : (199720081903194275678785222309530637535987886814563216527855821673850079622538992968863575716139485569216499298782164769765406441500166974987381424146751 : Int) * ((7 * 2 ^ 507 : Nat) : Int) = (199720081903194275678785222309530637535987886814563216527855821673850079622538992968863575716139485569216499298782164769765406441500166974987381424146751 : Int) * ((7 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G014082P06AtanSeries.hi) = q11EdgeS001G014082P06AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G014082P06AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_5c1bba347463979e : q11EdgeS001G014082P06AtanPositive.lo = N3.frac (420318560320660501558240357543570072739097873094660258730191216186039185764596989409860619903222082122723271360146711931201265024414944409946910390850069892525553570033) (((667572021484375 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G014082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_015d1d2aa2ac2854 : q11EdgeS001G014082P06AtanPositive.hi = N3.frac (420318560320914924832204999213610220478160391868740999279317060738241719634029982778864299422985538606699269372499455228264913887931084923407523162732967513764158287631) (((667572021484375 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G014082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G014082P06AtanPositive_exact : atanP q11EdgeS001G014082P06AtanMagnitude = q11EdgeS001G014082P06AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G014082P06AtanMagnitude q11EdgeS001G014082P06AtanReduced q11EdgeS001G014082P06AtanShifted q11EdgeS001G014082P06AtanPositive
    q11EdgeS001G014082P06AtanReduced_exact q11EdgeS001G014082P06AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G014082P06AtanMagnitude = N3.frac (5851616196675640987) (399083452500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (399083452500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 399083452499999999 rfl
  have hInt7 : (1 : Int) * 399083452500000000 < (5851616196675640987 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5452532744175640986 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G014082P06AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G014082P06AtanShifted.lo = N3.frac (199720081900526454304242531194865173557294779795845994709384562268419768332678433748970232562877566113677388394394313839183252079288630542683919754573505) (((7 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_83fe5d0fdab24fd4
  have hBridge24 : q11EdgeS001G014082P06AtanShifted.hi = N3.frac (199720081903194275678785222309530637535987886814563216527855821673850079622538992968863575716139485569216499298782164769765406441500166974987381424146751) (((7 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1d85955f2578fd18
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((7 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt32 : (((667572021484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 667572021484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 667572021484374)
  have hInt33 : ((157079632679489661923 : Int) * ((7 * 2 ^ 507 : Nat) : Int) - (199720081903194275678785222309530637535987886814563216527855821673850079622538992968863575716139485569216499298782164769765406441500166974987381424146751 : Int) * 100000000000000000000) * (((667572021484375 * 2 ^ 507 : Nat) : Int) : Int) = (420318560320660501558240357543570072739097873094660258730191216186039185764596989409860619903222082122723271360146711931201265024414944409946910390850069892525553570033 : Int) * 100000000000000000000 * ((7 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G014082P06AtanShifted.hi) = N3.frac (420318560320660501558240357543570072739097873094660258730191216186039185764596989409860619903222082122723271360146711931201265024414944409946910390850069892525553570033) (((667572021484375 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((7 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt42 : (((667572021484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 667572021484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 667572021484374)
  have hInt43 : ((314159265358979323847 : Int) * ((7 * 2 ^ 507 : Nat) : Int) - (199720081900526454304242531194865173557294779795845994709384562268419768332678433748970232562877566113677388394394313839183252079288630542683919754573505 : Int) * 200000000000000000000) * (((667572021484375 * 2 ^ 507 : Nat) : Int) : Int) = (420318560320914924832204999213610220478160391868740999279317060738241719634029982778864299422985538606699269372499455228264913887931084923407523162732967513764158287631 : Int) * 200000000000000000000 * ((7 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G014082P06AtanShifted.lo) = N3.frac (420318560320914924832204999213610220478160391868740999279317060738241719634029982778864299422985538606699269372499455228264913887931084923407523162732967513764158287631) (((667572021484375 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G014082P06AtanPositive.lo = N3.frac (420318560320660501558240357543570072739097873094660258730191216186039185764596989409860619903222082122723271360146711931201265024414944409946910390850069892525553570033) (((667572021484375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5c1bba347463979e
  have hBridge46 : q11EdgeS001G014082P06AtanPositive.hi = N3.frac (420318560320914924832204999213610220478160391868740999279317060738241719634029982778864299422985538606699269372499455228264913887931084923407523162732967513764158287631) (((667572021484375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_015d1d2aa2ac2854
  have hInt47 : (((667572021484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 667572021484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 667572021484374)
  have hInt48 : (((667572021484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 667572021484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 667572021484374)
  have hInt49 : (420318560320660501558240357543570072739097873094660258730191216186039185764596989409860619903222082122723271360146711931201265024414944409946910390850069892525553570033 : Int) * ((667572021484375 * 2 ^ 507 : Nat) : Int) = (420318560320660501558240357543570072739097873094660258730191216186039185764596989409860619903222082122723271360146711931201265024414944409946910390850069892525553570033 : Int) * ((667572021484375 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G014082P06AtanShifted.hi) = q11EdgeS001G014082P06AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((667572021484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 667572021484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 667572021484374)
  have hInt52 : (((667572021484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 667572021484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 667572021484374)
  have hInt53 : (420318560320914924832204999213610220478160391868740999279317060738241719634029982778864299422985538606699269372499455228264913887931084923407523162732967513764158287631 : Int) * ((667572021484375 * 2 ^ 507 : Nat) : Int) = (420318560320914924832204999213610220478160391868740999279317060738241719634029982778864299422985538606699269372499455228264913887931084923407523162732967513764158287631 : Int) * ((667572021484375 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G014082P06AtanShifted.lo) = q11EdgeS001G014082P06AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G014082P06AtanValue_exact : atanI q11EdgeS001G014082P06AtanArgument = q11EdgeS001G014082P06AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G014082P06AtanArgument q11EdgeS001G014082P06AtanMagnitude q11EdgeS001G014082P06AtanPositive q11EdgeS001G014082P06AtanValue
    q11EdgeS001G014082P06AtanMagnitude_exact q11EdgeS001G014082P06AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G014082P06AtanArgument = N3.frac (5851616196675640987) (399083452500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (399083452500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 399083452499999999 rfl
  have hInt7 : (0 : Int) * 399083452500000000 ≤ (5851616196675640987 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5851616196675640987 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G014082P06AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G014082P06AtanPositive.lo = N3.frac (420318560320660501558240357543570072739097873094660258730191216186039185764596989409860619903222082122723271360146711931201265024414944409946910390850069892525553570033) (((667572021484375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5c1bba347463979e
  have hBridge10 : q11EdgeS001G014082P06AtanPositive.hi = N3.frac (420318560320914924832204999213610220478160391868740999279317060738241719634029982778864299422985538606699269372499455228264913887931084923407523162732967513764158287631) (((667572021484375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_015d1d2aa2ac2854
  have hInt11 : 0 < ((667572021484375 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 667572021484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 667572021484374)
  have hInt12 : (1652237466445 : Int) * ((667572021484375 * 2 ^ 507 : Nat) : Int) ≤ (420318560320660501558240357543570072739097873094660258730191216186039185764596989409860619903222082122723271360146711931201265024414944409946910390850069892525553570033 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 175056466206214354987086992423703926579843921018234456447866701390590258869400899686980646610866958262841611608566416080099518220384460611078992822140781462471844036608 rfl
  have hInt13 : (420318560320660501558240357543570072739097873094660258730191216186039185764596989409860619903222082122723271360146711931201265024414944409946910390850069892525553570033 : Int) * 1099511627776 < ((1652237466445 : Int)+1) * ((667572021484375 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 104652203902098548944704119365763774415230472564546958669113762191843048928850099875798780223621922353078881419911617331332620400479769752364606947459218537528155963391 rfl
  have hBridge14 : (rdn q11EdgeS001G014082P06AtanPositive.lo) = N3.frac (1652237466445) 1099511627776 := root129_rdn_cert (1652237466445 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((667572021484375 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 667572021484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 667572021484374)
  have hInt16 : ((1652237466447 : Int)-1) * ((667572021484375 * 2 ^ 507 : Nat) : Int) < (420318560320914924832204999213610220478160391868740999279317060738241719634029982778864299422985538606699269372499455228264913887931084923407523162732967513764158287631 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 175089144198863814749697812482392343104844566656338478793836058620199340384599792232753220952969312723026456633614065671391494403739017923015521036157363799681616838655 rfl
  have hInt17 : (420318560320914924832204999213610220478160391868740999279317060738241719634029982778864299422985538606699269372499455228264913887931084923407523162732967513764158287631 : Int) * 1099511627776 ≤ (1652237466447 : Int) * ((667572021484375 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 104619525909449089182093299307075357890229826926442936323144404962233967413651207330026205881519567892894036394863967740040644217125212440428078733442636200318383161344 rfl
  have hBridge18 : (rup q11EdgeS001G014082P06AtanPositive.hi) = N3.frac (1652237466447) 1099511627776 := root129_rup_cert (1652237466447 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G014082P06AtanValue.lo = N3.frac (1652237466445) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G014082P06AtanValue.hi = N3.frac (1652237466447) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1652237466445 : Int) * 1099511627776 = (1652237466445 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G014082P06AtanPositive.lo) = q11EdgeS001G014082P06AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1652237466447 : Int) * 1099511627776 = (1652237466447 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G014082P06AtanPositive.hi) = q11EdgeS001G014082P06AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G014082P06 : EV := ⟨⟨((-859110049719 : Rat) / 1099511627776), ((-214777512429 : Rat) / 274877906944)⟩, ⟨((748050482649 : Rat) / 2199023255552), ((748050482651 : Rat) / 2199023255552)⟩, ⟨((1652237466445 : Rat) / 1099511627776), ((1652237466447 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G014082P06AtU_exact : edge q11EdgeS001G014082P06U q11EdgeS001G014082Y = q11EdgeS001G014082P06 := by
  refine q11Edge082_exact q11EdgeS001G014082P06U q11EdgeS001G014082Y q11EdgeS001G014082P06LogArgument q11EdgeS001G014082P06AtanArgument q11EdgeS001G014082P06LogValue q11EdgeS001G014082P06AtanValue q11EdgeS001G014082P06
    q11EdgeS001G014082P06LogArgument_exact q11EdgeS001G014082P06AtanArgument_exact q11EdgeS001G014082P06LogValue_exact q11EdgeS001G014082P06AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G014082P06U = N3.frac (17554848590026922961) (12521866988326445000) := rfl
  have hBridge5 : q11EdgeS001G014082Y = N3.frac (239450071500000) (2504373397665289) := rfl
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
  have hInt17 : 0 < (12521866988326445000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12521866988326444999 rfl
  have hInt18 : (0 : Int) * 12521866988326445000 ≤ (17554848590026922961 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17554848590026922961 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G014082P06U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (2504373397665289 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2504373397665288 rfl
  have hInt22 : (0 : Int) * 2504373397665289 ≤ (239450071500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 239450071500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G014082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G014082P06LogValue.lo = N3.frac (748050482649) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G014082P06LogValue.hi = N3.frac (748050482651) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (748050482649 : Int) * (2199023255552 : Int) = (748050482649 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G014082P06LogValue.lo) = N3.frac (748050482649) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (748050482651 : Int) * (2199023255552 : Int) = (748050482651 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G014082P06LogValue.hi) = N3.frac (748050482651) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G014082P06AtanValue.lo = N3.frac (1652237466445) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G014082P06AtanValue.hi = N3.frac (1652237466447) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((748050482649 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1450972772903 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G014082P06LogValue.lo) - (1 : Rat)) = N3.frac (-1450972772903) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (12521866988326445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (27535876710258736664034672640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (17554848590026922961 : Int) * (-1450972772903 : Int) * (27535876710258736664034672640000 : Int) = (-25471607336563684240146929325783 : Int) * 12521866988326445000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G014082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G014082P06LogValue.lo) - (1 : Rat))) = N3.frac (-25471607336563684240146929325783) (27535876710258736664034672640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (2504373397665289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (86049614719558552075108352 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (239450071500000 : Int) * (1652237466445 : Int) * (86049614719558552075108352 : Int) = (12363386858601065650546875 : Int) * 2504373397665289 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G014082Y * q11EdgeS001G014082P06AtanValue.lo) = N3.frac (12363386858601065650546875) (86049614719558552075108352) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (27535876710258736664034672640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (86049614719558552075108352 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (27535876710258736664034672640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-25471607336563684240146929325783 : Int) * 86049614719558552075108352 + (12363386858601065650546875 : Int) * 27535876710258736664034672640000) * (27535876710258736664034672640000 : Int) = (-21515323541811343231971929325783 : Int) * 27535876710258736664034672640000 * 86049614719558552075108352 := rfl
  have hBridge57 : ((q11EdgeS001G014082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G014082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS001G014082Y * q11EdgeS001G014082P06AtanValue.lo)) = N3.frac (-21515323541811343231971929325783) (27535876710258736664034672640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((748050482651 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1450972772901 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G014082P06LogValue.hi) - (1 : Rat)) = N3.frac (-1450972772901) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (12521866988326445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (27535876710258736664034672640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (17554848590026922961 : Int) * (-1450972772901 : Int) * (27535876710258736664034672640000 : Int) = (-25471607336528574542966875479861 : Int) * 12521866988326445000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS001G014082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G014082P06LogValue.hi) - (1 : Rat))) = N3.frac (-25471607336528574542966875479861) (27535876710258736664034672640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (2504373397665289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (86049614719558552075108352 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (239450071500000 : Int) * (1652237466447 : Int) * (86049614719558552075108352 : Int) = (12363386858616031280015625 : Int) * 2504373397665289 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G014082Y * q11EdgeS001G014082P06AtanValue.hi) = N3.frac (12363386858616031280015625) (86049614719558552075108352) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (27535876710258736664034672640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (86049614719558552075108352 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (27535876710258736664034672640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-25471607336528574542966875479861 : Int) * 86049614719558552075108352 + (12363386858616031280015625 : Int) * 27535876710258736664034672640000) * (27535876710258736664034672640000 : Int) = (-21515323541771444533361875479861 : Int) * 27535876710258736664034672640000 * 86049614719558552075108352 := rfl
  have hBridge77 : ((q11EdgeS001G014082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G014082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS001G014082Y * q11EdgeS001G014082P06AtanValue.hi)) = N3.frac (-21515323541771444533361875479861) (27535876710258736664034672640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (27535876710258736664034672640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-859110049719 : Int) * 27535876710258736664034672640000 ≤ (-21515323541811343231971929325783 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 22353820306459031559392452411392 rfl
  have hInt80 : (-21515323541811343231971929325783 : Int) * 1099511627776 < ((-859110049719 : Int)+1) * 27535876710258736664034672640000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5182056403799705104642220228607 rfl
  have hBridge81 : (rdn ((q11EdgeS001G014082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G014082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS001G014082Y * q11EdgeS001G014082P06AtanValue.lo))) = N3.frac (-859110049719) 1099511627776 := root129_rdn_cert (-859110049719 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (27535876710258736664034672640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-859110049716 : Int)-1) * 27535876710258736664034672640000 < (-21515323541771444533361875479861 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11151149940825891040030426660863 rfl
  have hInt84 : (-21515323541771444533361875479861 : Int) * 1099511627776 ≤ (-859110049716 : Int) * 27535876710258736664034672640000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16384726769432845624004245979136 rfl
  have hBridge85 : (rup ((q11EdgeS001G014082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G014082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS001G014082Y * q11EdgeS001G014082P06AtanValue.hi))) = N3.frac (-859110049716) 1099511627776 := root129_rup_cert (-859110049716 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G014082P06.g.lo = N3.frac (-859110049719) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-859110049719 : Int) * 1099511627776 = (-859110049719 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G014082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G014082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS001G014082Y * q11EdgeS001G014082P06AtanValue.lo))) = q11EdgeS001G014082P06.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G014082P06.g.hi = N3.frac (-214777512429) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-859110049716 : Int) * 274877906944 = (-214777512429 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G014082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G014082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS001G014082Y * q11EdgeS001G014082P06AtanValue.hi))) = q11EdgeS001G014082P06.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G014082P06.l.lo = N3.frac (748050482649) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (748050482649 : Int) * 2199023255552 = (748050482649 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G014082P06LogValue.lo) = q11EdgeS001G014082P06.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G014082P06.l.hi = N3.frac (748050482651) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (748050482651 : Int) * 2199023255552 = (748050482651 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G014082P06LogValue.hi) = q11EdgeS001G014082P06.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G014082P06.a.lo = N3.frac (1652237466445) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1652237466445 : Int) * 1099511627776 = (1652237466445 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G014082P06AtanValue.lo = q11EdgeS001G014082P06.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G014082P06.a.hi = N3.frac (1652237466447) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1652237466447 : Int) * 1099511627776 = (1652237466447 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G014082P06AtanValue.hi = q11EdgeS001G014082P06.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G014082P06_exact : edge (q11EdgeS001G014082X - pinnedEdge 6) q11EdgeS001G014082Y = q11EdgeS001G014082P06 := by
  rw [q11EdgeS001G014082P06U_exact]
  exact q11EdgeS001G014082P06AtU_exact

end Li2Lean.P0.Q11Data
end
