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
def q11EdgeS001G014082P08U : Rat := ((14424381842945311711 : Rat) / 12521866988326445000)
def q11EdgeS001G014082P08LogArgument : Rat := ((209496199969624264929500317554953747521 : Rat) / 156797152873339593881901886338025000000)
def q11EdgeS001G014082P08AtanArgument : Rat := ((14424381842945311711 : Rat) / 1197250357500000000)
theorem q11EdgeS001G014082P08U_exact : q11EdgeS001G014082X - pinnedEdge 8 = q11EdgeS001G014082P08U := by
  have hBridge1 : q11EdgeS001G014082X = N3.frac (30076715578353367961) (12521866988326445000) := rfl
  have hBridge2 : pinnedEdge 8 = N3.frac (40) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (12521866988326445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12521866988326445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((30076715578353367961 : Int) * 32 - (40 : Int) * 12521866988326445000) * (12521866988326445000 : Int) = (14424381842945311711 : Int) * 12521866988326445000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G014082X - pinnedEdge 8) = N3.frac (14424381842945311711) (12521866988326445000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G014082P08U = N3.frac (14424381842945311711) (12521866988326445000) := rfl
  have hInt9 : (12521866988326445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (12521866988326445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (14424381842945311711 : Int) * 12521866988326445000 = (14424381842945311711 : Int) * 12521866988326445000 := rfl
  have hBridge12 : (q11EdgeS001G014082X - pinnedEdge 8) = q11EdgeS001G014082P08U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G014082P08LogArgument_exact : q11EdgeS001G014082P08U ^ 2 + q11EdgeS001G014082Y ^ 2 = q11EdgeS001G014082P08LogArgument := by
  have hBridge1 : q11EdgeS001G014082P08U = N3.frac (14424381842945311711) (12521866988326445000) := rfl
  have hInt2 : (12521866988326445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (12521866988326445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (156797152873339593881901886338025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (14424381842945311711 : Int) * (14424381842945311711 : Int) * (156797152873339593881901886338025000000 : Int) = (208062791551090387123250317554953747521 : Int) * 12521866988326445000 * 12521866988326445000 := rfl
  have hBridge6 : (q11EdgeS001G014082P08U * q11EdgeS001G014082P08U) = N3.frac (208062791551090387123250317554953747521) (156797152873339593881901886338025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G014082P08U ^ 2) = (q11EdgeS001G014082P08U * q11EdgeS001G014082P08U) := pow_two q11EdgeS001G014082P08U
  have hBridge8 : (q11EdgeS001G014082P08U ^ 2) = N3.frac (208062791551090387123250317554953747521) (156797152873339593881901886338025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((208062791551090387123250317554953747521 : Int) * 6271886114933583755276075453521 + (57336336741355112250000000000 : Int) * 156797152873339593881901886338025000000) * (156797152873339593881901886338025000000 : Int) = (209496199969624264929500317554953747521 : Int) * 156797152873339593881901886338025000000 * 6271886114933583755276075453521 := rfl
  have hBridge21 : ((q11EdgeS001G014082P08U ^ 2) + (q11EdgeS001G014082Y ^ 2)) = N3.frac (209496199969624264929500317554953747521) (156797152873339593881901886338025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G014082P08LogArgument = N3.frac (209496199969624264929500317554953747521) (156797152873339593881901886338025000000) := rfl
  have hInt23 : (156797152873339593881901886338025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (156797152873339593881901886338025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (209496199969624264929500317554953747521 : Int) * 156797152873339593881901886338025000000 = (209496199969624264929500317554953747521 : Int) * 156797152873339593881901886338025000000 := rfl
  have hBridge26 : ((q11EdgeS001G014082P08U ^ 2) + (q11EdgeS001G014082Y ^ 2)) = q11EdgeS001G014082P08LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G014082P08AtanArgument_exact : q11EdgeS001G014082P08U / q11EdgeS001G014082Y = q11EdgeS001G014082P08AtanArgument := by
  have hBridge1 : q11EdgeS001G014082P08U = N3.frac (14424381842945311711) (12521866988326445000) := rfl
  have hBridge2 : q11EdgeS001G014082Y = N3.frac (239450071500000) (2504373397665289) := rfl
  have hInt3 : (12521866988326445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2504373397665289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1197250357500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (239450071500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (14424381842945311711 : Int) * 2504373397665289 * (1197250357500000000 : Int) = (14424381842945311711 : Int) * 12521866988326445000 * (239450071500000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G014082P08U / q11EdgeS001G014082Y) = N3.frac (14424381842945311711) (1197250357500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G014082P08AtanArgument = N3.frac (14424381842945311711) (1197250357500000000) := rfl
  have hInt10 : (1197250357500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1197250357500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (14424381842945311711 : Int) * 1197250357500000000 = (14424381842945311711 : Int) * 1197250357500000000 := rfl
  have hBridge13 : (q11EdgeS001G014082P08U / q11EdgeS001G014082Y) = q11EdgeS001G014082P08AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G014082P08LogK : Int := 1
def q11EdgeS001G014082P08LogDown : Rat := ((367263537029 : Rat) / 549755813888)
def q11EdgeS001G014082P08LogUp : Rat := ((734527074059 : Rat) / 1099511627776)
def q11EdgeS001G014082P08LogY : Rat := ((-182492276859 : Rat) / 917019350917)
theorem q11EdgeS001G014082P08LogK_exact : logRed q11EdgeS001G014082P08LogArgument = q11EdgeS001G014082P08LogK := by
  have hBridge1 : q11EdgeS001G014082P08LogArgument = N3.frac (209496199969624264929500317554953747521) (156797152873339593881901886338025000000) := rfl
  have hInt2 : (156797152873339593881901886338025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (27579905190449329967322374649181354881 : Int) * 209496199969624264929500317554953747521 + (-36849427601462983786359496832074040207 : Int) * 156797152873339593881901886338025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G014082P08LogArgument.num = (209496199969624264929500317554953747521 : Int) ∧ q11EdgeS001G014082P08LogArgument.den = (156797152873339593881901886338025000000 : Nat) := N3.canonical hInt2 (27579905190449329967322374649181354881) (-36849427601462983786359496832074040207) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 127 ≤ 209496199969624264929500317554953747521 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (209496199969624264929500317554953747521 : Nat) < 2 ^ (127 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 209496199969624264929500317554953747521 = 127 := N3.log2 hInt5 hInt6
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
  have hInt21 : (209496199969624264929500317554953747521 : Int) * 1 * (313594305746679187763803772676050000000 : Int) = (209496199969624264929500317554953747521 : Int) * 156797152873339593881901886338025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS001G014082P08LogArgument / pow2z (1 : Int)) = N3.frac (209496199969624264929500317554953747521) (313594305746679187763803772676050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (209496199969624264929500317554953747521 : Int) * 3 ≤ (4 : Int) * 313594305746679187763803772676050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 625888623077843956266714138039338757437 rfl
  have hBridge42 : (q11EdgeS001G014082P08LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (313594305746679187763803772676050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 313594305746679187763803772676049999999 rfl
  have hInt45 : (2 : Int) * 313594305746679187763803772676050000000 ≤ (209496199969624264929500317554953747521 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1299988415514419260893407312761242563 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G014082P08LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (127 : Int) - 126 = 1 := rfl
  have he : (Nat.log2 q11EdgeS001G014082P08LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G014082P08LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 209496199969624264929500317554953747521 : Int) - (Nat.log2 156797152873339593881901886338025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G014082P08LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS001G014082P08LogDown_exact : rdn (q11EdgeS001G014082P08LogArgument / pow2z q11EdgeS001G014082P08LogK) = q11EdgeS001G014082P08LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G014082P08LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G014082P08LogK]
  have hBridge8 : pow2z q11EdgeS001G014082P08LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G014082P08LogArgument = N3.frac (209496199969624264929500317554953747521) (156797152873339593881901886338025000000) := rfl
  have hInt10 : (156797152873339593881901886338025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (313594305746679187763803772676050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (209496199969624264929500317554953747521 : Int) * 1 * (313594305746679187763803772676050000000 : Int) = (209496199969624264929500317554953747521 : Int) * 156797152873339593881901886338025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G014082P08LogArgument / pow2z q11EdgeS001G014082P08LogK) = N3.frac (209496199969624264929500317554953747521) (313594305746679187763803772676050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (313594305746679187763803772676050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (734527074058 : Int) * 313594305746679187763803772676050000000 ≤ (209496199969624264929500317554953747521 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 129858549591582892955328076295134743296 rfl
  have hInt18 : (209496199969624264929500317554953747521 : Int) * 1099511627776 < ((734527074058 : Int)+1) * 313594305746679187763803772676050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 183735756155096294808475696380915256703 rfl
  have hBridge19 : (rdn (q11EdgeS001G014082P08LogArgument / pow2z q11EdgeS001G014082P08LogK)) = N3.frac (734527074058) 1099511627776 := root129_rdn_cert (734527074058 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G014082P08LogDown = N3.frac (367263537029) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (734527074058 : Int) * 549755813888 = (367263537029 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G014082P08LogArgument / pow2z q11EdgeS001G014082P08LogK)) = q11EdgeS001G014082P08LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G014082P08LogUp_exact : rup (q11EdgeS001G014082P08LogArgument / pow2z q11EdgeS001G014082P08LogK) = q11EdgeS001G014082P08LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G014082P08LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G014082P08LogK]
  have hBridge8 : pow2z q11EdgeS001G014082P08LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G014082P08LogArgument = N3.frac (209496199969624264929500317554953747521) (156797152873339593881901886338025000000) := rfl
  have hInt10 : (156797152873339593881901886338025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (313594305746679187763803772676050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (209496199969624264929500317554953747521 : Int) * 1 * (313594305746679187763803772676050000000 : Int) = (209496199969624264929500317554953747521 : Int) * 156797152873339593881901886338025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G014082P08LogArgument / pow2z q11EdgeS001G014082P08LogK) = N3.frac (209496199969624264929500317554953747521) (313594305746679187763803772676050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (313594305746679187763803772676050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((734527074059 : Int)-1) * 313594305746679187763803772676050000000 < (209496199969624264929500317554953747521 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 129858549591582892955328076295134743295 rfl
  have hInt18 : (209496199969624264929500317554953747521 : Int) * 1099511627776 ≤ (734527074059 : Int) * 313594305746679187763803772676050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 183735756155096294808475696380915256704 rfl
  have hBridge19 : (rup (q11EdgeS001G014082P08LogArgument / pow2z q11EdgeS001G014082P08LogK)) = N3.frac (734527074059) 1099511627776 := root129_rup_cert (734527074059 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G014082P08LogUp = N3.frac (734527074059) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (734527074059 : Int) * 1099511627776 = (734527074059 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G014082P08LogArgument / pow2z q11EdgeS001G014082P08LogK)) = q11EdgeS001G014082P08LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G014082P08LogY_exact : logCoordinate q11EdgeS001G014082P08LogDown = q11EdgeS001G014082P08LogY := by
  have hBridge1 : q11EdgeS001G014082P08LogDown = N3.frac (367263537029) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((367263537029 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-182492276859 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS001G014082P08LogDown - (1 : Rat)) = N3.frac (-182492276859) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((367263537029 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (917019350917 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS001G014082P08LogDown + (1 : Rat)) = N3.frac (917019350917) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (917019350917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (917019350917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-182492276859 : Int) * 549755813888 * (917019350917 : Int) = (-182492276859 : Int) * 549755813888 * (917019350917 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G014082P08LogDown - (1 : Rat)) / (q11EdgeS001G014082P08LogDown + (1 : Rat))) = N3.frac (-182492276859) (917019350917) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G014082P08LogDown = ((q11EdgeS001G014082P08LogDown - (1 : Rat)) / (q11EdgeS001G014082P08LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G014082P08LogDown = N3.frac (-182492276859) (917019350917) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G014082P08LogY = N3.frac (-182492276859) (917019350917) := rfl
  have hInt23 : (917019350917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (917019350917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-182492276859 : Int) * 917019350917 = (-182492276859 : Int) * 917019350917 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G014082P08LogDown = q11EdgeS001G014082P08LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G014082P08LogH0 : Rat := ((164089107010148619527527391978809893524932759544722792204937561384207077995564098930688206349826177099367312827510483501228 : Rat) / 161899583641917939608829587546065017262693671371218285630620444745090607035097946720163002197634256205019789347896534527865)
def q11EdgeS001G014082P08LogH1 : Rat := ((197234035207024631925181997633198822808633130926250989132721137840710023167271106328938760896650369 : Rat) / 577577126991545829180396159190650353907542895442689582036461321460802808905979750718535119589112355)
def q11EdgeS001G014082P08LogH2 : Rat := ((47125536843750568254592334486240754652879578173423781121525109282798389088 : Rat) / 228945299247024554742244898620749652898004142692715124164189913830797917065)
def q11EdgeS001G014082P08LogH3 : Rat := ((8026061878150826949780749092328177303531941611335 : Rat) / 54450857831227984457490462197102484766919699294717)
def q11EdgeS001G014082P08LogH4 : Rat := ((9549900269537233038302708 : Rat) / 83251524505667362885348011)
def q11EdgeS001G014082P08LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G014082P08LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G014082P08LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G014082P08LogP1 : Rat := ((33303431113181906905881 : Rat) / 840924489956235988740889)
def q11EdgeS001G014082P08LogP2 : Rat := ((1109118523910452666987006806273513198992386161 : Rat) / 707153997808155642305070937624707594375580510321)
def q11EdgeS001G014082P08LogP3 : Rat := ((36937452357405760094588762800157793942097895890190346406424633912841 : Rat) / 594663114927336505824012723690258838696114656344714608218675100859215369)
def q11EdgeS001G014082P08LogP4 : Rat := ((1230143900081301364369003757153805699812794524315773807915354888197472162076936048544317921 : Rat) / 500066776616056994961381956009221085634236273110553750680918893039656111606908875080982787523041)
def q11EdgeS001G014082P08LogP5 : Rat := ((40968012635658546758308204894346218322908472150450783824053017286032474324926461545131162592858283360112688593401 : Rat) / 420518399069916726256700227392376668214788756808359183456156999337897680610644017454968836876972094039012439864666323449)
def q11EdgeS001G014082P08LogP6 : Rat := ((1364375386655620343773653120131165533371546593152110240090853934049985415240533966222053160813394845882526276161510317158826657984691281 : Rat) / 353624220255082625418326079524430969174018119333041997691245776266054915418429665883310049698972920735473133434604705960608718213474850325806161)
theorem q11EdgeS001G014082P08LogH6_exact : hsum (q11EdgeS001G014082P08LogY ^ 2) 6 0 = q11EdgeS001G014082P08LogH6 := by
  have hBridge1 : q11EdgeS001G014082P08LogY = N3.frac (-182492276859) (917019350917) := rfl
  have hInt2 : (917019350917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (917019350917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (840924489956235988740889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-182492276859 : Int) * (-182492276859 : Int) * (840924489956235988740889 : Int) = (33303431113181906905881 : Int) * 917019350917 * 917019350917 := rfl
  have hBridge6 : (q11EdgeS001G014082P08LogY * q11EdgeS001G014082P08LogY) = N3.frac (33303431113181906905881) (840924489956235988740889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G014082P08LogY ^ 2) = (q11EdgeS001G014082P08LogY * q11EdgeS001G014082P08LogY) := pow_two q11EdgeS001G014082P08LogY
  have hBridge8 : (q11EdgeS001G014082P08LogY ^ 2) = N3.frac (33303431113181906905881) (840924489956235988740889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G014082P08LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G014082P08LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G014082P08LogH5_exact : hsum (q11EdgeS001G014082P08LogY ^ 2) 5 1 = q11EdgeS001G014082P08LogH5 := by
  have hBridge1 : q11EdgeS001G014082P08LogY = N3.frac (-182492276859) (917019350917) := rfl
  have hInt2 : (917019350917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (917019350917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (840924489956235988740889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-182492276859 : Int) * (-182492276859 : Int) * (840924489956235988740889 : Int) = (33303431113181906905881 : Int) * 917019350917 * 917019350917 := rfl
  have hBridge6 : (q11EdgeS001G014082P08LogY * q11EdgeS001G014082P08LogY) = N3.frac (33303431113181906905881) (840924489956235988740889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G014082P08LogY ^ 2) = (q11EdgeS001G014082P08LogY * q11EdgeS001G014082P08LogY) := pow_two q11EdgeS001G014082P08LogY
  have hBridge8 : (q11EdgeS001G014082P08LogY ^ 2) = N3.frac (33303431113181906905881) (840924489956235988740889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G014082P08LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G014082P08LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (840924489956235988740889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (33303431113181906905881 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 840924489956235988740889 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G014082P08LogY ^ 2) * q11EdgeS001G014082P08LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G014082P08LogY ^ 2) * q11EdgeS001G014082P08LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G014082P08LogY ^ 2) * q11EdgeS001G014082P08LogH6)) = q11EdgeS001G014082P08LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G014082P08LogY ^ 2) 5 0 q11EdgeS001G014082P08LogH6 q11EdgeS001G014082P08LogH5 q11EdgeS001G014082P08LogH6_exact hBridge32
theorem q11EdgeS001G014082P08LogH4_exact : hsum (q11EdgeS001G014082P08LogY ^ 2) 4 2 = q11EdgeS001G014082P08LogH4 := by
  have hBridge1 : q11EdgeS001G014082P08LogY = N3.frac (-182492276859) (917019350917) := rfl
  have hInt2 : (917019350917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (917019350917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (840924489956235988740889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-182492276859 : Int) * (-182492276859 : Int) * (840924489956235988740889 : Int) = (33303431113181906905881 : Int) * 917019350917 * 917019350917 := rfl
  have hBridge6 : (q11EdgeS001G014082P08LogY * q11EdgeS001G014082P08LogY) = N3.frac (33303431113181906905881) (840924489956235988740889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G014082P08LogY ^ 2) = (q11EdgeS001G014082P08LogY * q11EdgeS001G014082P08LogY) := pow_two q11EdgeS001G014082P08LogY
  have hBridge8 : (q11EdgeS001G014082P08LogY ^ 2) = N3.frac (33303431113181906905881) (840924489956235988740889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G014082P08LogH4 = N3.frac (9549900269537233038302708) (83251524505667362885348011) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G014082P08LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (840924489956235988740889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9250169389518595876149779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (33303431113181906905881 : Int) * (1 : Int) * (9250169389518595876149779 : Int) = (33303431113181906905881 : Int) * 840924489956235988740889 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G014082P08LogY ^ 2) * q11EdgeS001G014082P08LogH5) = N3.frac (33303431113181906905881) (9250169389518595876149779) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9250169389518595876149779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (83251524505667362885348011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9250169389518595876149779 + (33303431113181906905881 : Int) * 9) * (83251524505667362885348011 : Int) = (9549900269537233038302708 : Int) * 9 * 9250169389518595876149779 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G014082P08LogY ^ 2) * q11EdgeS001G014082P08LogH5)) = N3.frac (9549900269537233038302708) (83251524505667362885348011) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (83251524505667362885348011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (83251524505667362885348011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (9549900269537233038302708 : Int) * 83251524505667362885348011 = (9549900269537233038302708 : Int) * 83251524505667362885348011 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G014082P08LogY ^ 2) * q11EdgeS001G014082P08LogH5)) = q11EdgeS001G014082P08LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G014082P08LogY ^ 2) 4 1 q11EdgeS001G014082P08LogH5 q11EdgeS001G014082P08LogH4 q11EdgeS001G014082P08LogH5_exact hBridge32
theorem q11EdgeS001G014082P08LogH3_exact : hsum (q11EdgeS001G014082P08LogY ^ 2) 3 3 = q11EdgeS001G014082P08LogH3 := by
  have hBridge1 : q11EdgeS001G014082P08LogY = N3.frac (-182492276859) (917019350917) := rfl
  have hInt2 : (917019350917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (917019350917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (840924489956235988740889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-182492276859 : Int) * (-182492276859 : Int) * (840924489956235988740889 : Int) = (33303431113181906905881 : Int) * 917019350917 * 917019350917 := rfl
  have hBridge6 : (q11EdgeS001G014082P08LogY * q11EdgeS001G014082P08LogY) = N3.frac (33303431113181906905881) (840924489956235988740889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G014082P08LogY ^ 2) = (q11EdgeS001G014082P08LogY * q11EdgeS001G014082P08LogY) := pow_two q11EdgeS001G014082P08LogY
  have hBridge8 : (q11EdgeS001G014082P08LogY ^ 2) = N3.frac (33303431113181906905881) (840924489956235988740889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G014082P08LogH3 = N3.frac (8026061878150826949780749092328177303531941611335) (54450857831227984457490462197102484766919699294717) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G014082P08LogH4 = N3.frac (9549900269537233038302708) (83251524505667362885348011) := rfl
  have hInt19 : (840924489956235988740889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (83251524505667362885348011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7778693975889712065355780313871783538131385613531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (33303431113181906905881 : Int) * (9549900269537233038302708 : Int) * (7778693975889712065355780313871783538131385613531 : Int) = (35338271751587840632138396922341966485793713972 : Int) * 840924489956235988740889 * 83251524505667362885348011 := rfl
  have hBridge23 : ((q11EdgeS001G014082P08LogY ^ 2) * q11EdgeS001G014082P08LogH4) = N3.frac (35338271751587840632138396922341966485793713972) (7778693975889712065355780313871783538131385613531) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7778693975889712065355780313871783538131385613531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (54450857831227984457490462197102484766919699294717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 7778693975889712065355780313871783538131385613531 + (35338271751587840632138396922341966485793713972 : Int) * 7) * (54450857831227984457490462197102484766919699294717 : Int) = (8026061878150826949780749092328177303531941611335 : Int) * 7 * 7778693975889712065355780313871783538131385613531 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G014082P08LogY ^ 2) * q11EdgeS001G014082P08LogH4)) = N3.frac (8026061878150826949780749092328177303531941611335) (54450857831227984457490462197102484766919699294717) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (54450857831227984457490462197102484766919699294717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (54450857831227984457490462197102484766919699294717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8026061878150826949780749092328177303531941611335 : Int) * 54450857831227984457490462197102484766919699294717 = (8026061878150826949780749092328177303531941611335 : Int) * 54450857831227984457490462197102484766919699294717 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G014082P08LogY ^ 2) * q11EdgeS001G014082P08LogH4)) = q11EdgeS001G014082P08LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G014082P08LogY ^ 2) 3 2 q11EdgeS001G014082P08LogH4 q11EdgeS001G014082P08LogH3 q11EdgeS001G014082P08LogH4_exact hBridge32
theorem q11EdgeS001G014082P08LogH2_exact : hsum (q11EdgeS001G014082P08LogY ^ 2) 2 4 = q11EdgeS001G014082P08LogH2 := by
  have hBridge1 : q11EdgeS001G014082P08LogY = N3.frac (-182492276859) (917019350917) := rfl
  have hInt2 : (917019350917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (917019350917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (840924489956235988740889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-182492276859 : Int) * (-182492276859 : Int) * (840924489956235988740889 : Int) = (33303431113181906905881 : Int) * 917019350917 * 917019350917 := rfl
  have hBridge6 : (q11EdgeS001G014082P08LogY * q11EdgeS001G014082P08LogY) = N3.frac (33303431113181906905881) (840924489956235988740889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G014082P08LogY ^ 2) = (q11EdgeS001G014082P08LogY * q11EdgeS001G014082P08LogY) := pow_two q11EdgeS001G014082P08LogY
  have hBridge8 : (q11EdgeS001G014082P08LogY ^ 2) = N3.frac (33303431113181906905881) (840924489956235988740889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G014082P08LogH2 = N3.frac (47125536843750568254592334486240754652879578173423781121525109282798389088) (228945299247024554742244898620749652898004142692715124164189913830797917065) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G014082P08LogH3 = N3.frac (8026061878150826949780749092328177303531941611335) (54450857831227984457490462197102484766919699294717) := rfl
  have hInt19 : (840924489956235988740889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (54450857831227984457490462197102484766919699294717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (45789059849404910948448979724149930579600828538543024832837982766159583413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (33303431113181906905881 : Int) * (8026061878150826949780749092328177303531941611335 : Int) * (45789059849404910948448979724149930579600828538543024832837982766159583413 : Int) = (267295398869131461228670952418164814655749926976151257737425303327761135 : Int) * 840924489956235988740889 * 54450857831227984457490462197102484766919699294717 := rfl
  have hBridge23 : ((q11EdgeS001G014082P08LogY ^ 2) * q11EdgeS001G014082P08LogH3) = N3.frac (267295398869131461228670952418164814655749926976151257737425303327761135) (45789059849404910948448979724149930579600828538543024832837982766159583413) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (45789059849404910948448979724149930579600828538543024832837982766159583413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (228945299247024554742244898620749652898004142692715124164189913830797917065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 45789059849404910948448979724149930579600828538543024832837982766159583413 + (267295398869131461228670952418164814655749926976151257737425303327761135 : Int) * 5) * (228945299247024554742244898620749652898004142692715124164189913830797917065 : Int) = (47125536843750568254592334486240754652879578173423781121525109282798389088 : Int) * 5 * 45789059849404910948448979724149930579600828538543024832837982766159583413 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G014082P08LogY ^ 2) * q11EdgeS001G014082P08LogH3)) = N3.frac (47125536843750568254592334486240754652879578173423781121525109282798389088) (228945299247024554742244898620749652898004142692715124164189913830797917065) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (228945299247024554742244898620749652898004142692715124164189913830797917065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (228945299247024554742244898620749652898004142692715124164189913830797917065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (47125536843750568254592334486240754652879578173423781121525109282798389088 : Int) * 228945299247024554742244898620749652898004142692715124164189913830797917065 = (47125536843750568254592334486240754652879578173423781121525109282798389088 : Int) * 228945299247024554742244898620749652898004142692715124164189913830797917065 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G014082P08LogY ^ 2) * q11EdgeS001G014082P08LogH3)) = q11EdgeS001G014082P08LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G014082P08LogY ^ 2) 2 3 q11EdgeS001G014082P08LogH3 q11EdgeS001G014082P08LogH2 q11EdgeS001G014082P08LogH3_exact hBridge32
theorem q11EdgeS001G014082P08LogH1_exact : hsum (q11EdgeS001G014082P08LogY ^ 2) 1 5 = q11EdgeS001G014082P08LogH1 := by
  have hBridge1 : q11EdgeS001G014082P08LogY = N3.frac (-182492276859) (917019350917) := rfl
  have hInt2 : (917019350917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (917019350917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (840924489956235988740889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-182492276859 : Int) * (-182492276859 : Int) * (840924489956235988740889 : Int) = (33303431113181906905881 : Int) * 917019350917 * 917019350917 := rfl
  have hBridge6 : (q11EdgeS001G014082P08LogY * q11EdgeS001G014082P08LogY) = N3.frac (33303431113181906905881) (840924489956235988740889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G014082P08LogY ^ 2) = (q11EdgeS001G014082P08LogY * q11EdgeS001G014082P08LogY) := pow_two q11EdgeS001G014082P08LogY
  have hBridge8 : (q11EdgeS001G014082P08LogY ^ 2) = N3.frac (33303431113181906905881) (840924489956235988740889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G014082P08LogH1 = N3.frac (197234035207024631925181997633198822808633130926250989132721137840710023167271106328938760896650369) (577577126991545829180396159190650353907542895442689582036461321460802808905979750718535119589112355) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G014082P08LogH2 = N3.frac (47125536843750568254592334486240754652879578173423781121525109282798389088) (228945299247024554742244898620749652898004142692715124164189913830797917065) := rfl
  have hInt19 : (840924489956235988740889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (228945299247024554742244898620749652898004142692715124164189913830797917065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (192525708997181943060132053063550117969180965147563194012153773820267602968659916906178373196370785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (33303431113181906905881 : Int) * (47125536843750568254592334486240754652879578173423781121525109282798389088 : Int) * (192525708997181943060132053063550117969180965147563194012153773820267602968659916906178373196370785 : Int) = (1569442069947562955016648189882901613150721926229265040189121340147473399537063140920129233426528 : Int) * 840924489956235988740889 * 228945299247024554742244898620749652898004142692715124164189913830797917065 := rfl
  have hBridge23 : ((q11EdgeS001G014082P08LogY ^ 2) * q11EdgeS001G014082P08LogH2) = N3.frac (1569442069947562955016648189882901613150721926229265040189121340147473399537063140920129233426528) (192525708997181943060132053063550117969180965147563194012153773820267602968659916906178373196370785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (192525708997181943060132053063550117969180965147563194012153773820267602968659916906178373196370785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (577577126991545829180396159190650353907542895442689582036461321460802808905979750718535119589112355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 192525708997181943060132053063550117969180965147563194012153773820267602968659916906178373196370785 + (1569442069947562955016648189882901613150721926229265040189121340147473399537063140920129233426528 : Int) * 3) * (577577126991545829180396159190650353907542895442689582036461321460802808905979750718535119589112355 : Int) = (197234035207024631925181997633198822808633130926250989132721137840710023167271106328938760896650369 : Int) * 3 * 192525708997181943060132053063550117969180965147563194012153773820267602968659916906178373196370785 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G014082P08LogY ^ 2) * q11EdgeS001G014082P08LogH2)) = N3.frac (197234035207024631925181997633198822808633130926250989132721137840710023167271106328938760896650369) (577577126991545829180396159190650353907542895442689582036461321460802808905979750718535119589112355) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (577577126991545829180396159190650353907542895442689582036461321460802808905979750718535119589112355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (577577126991545829180396159190650353907542895442689582036461321460802808905979750718535119589112355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (197234035207024631925181997633198822808633130926250989132721137840710023167271106328938760896650369 : Int) * 577577126991545829180396159190650353907542895442689582036461321460802808905979750718535119589112355 = (197234035207024631925181997633198822808633130926250989132721137840710023167271106328938760896650369 : Int) * 577577126991545829180396159190650353907542895442689582036461321460802808905979750718535119589112355 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G014082P08LogY ^ 2) * q11EdgeS001G014082P08LogH2)) = q11EdgeS001G014082P08LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G014082P08LogY ^ 2) 1 4 q11EdgeS001G014082P08LogH2 q11EdgeS001G014082P08LogH1 q11EdgeS001G014082P08LogH2_exact hBridge32
theorem q11EdgeS001G014082P08LogH0_exact : hsum (q11EdgeS001G014082P08LogY ^ 2) 0 6 = q11EdgeS001G014082P08LogH0 := by
  have hBridge1 : q11EdgeS001G014082P08LogY = N3.frac (-182492276859) (917019350917) := rfl
  have hInt2 : (917019350917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (917019350917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (840924489956235988740889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-182492276859 : Int) * (-182492276859 : Int) * (840924489956235988740889 : Int) = (33303431113181906905881 : Int) * 917019350917 * 917019350917 := rfl
  have hBridge6 : (q11EdgeS001G014082P08LogY * q11EdgeS001G014082P08LogY) = N3.frac (33303431113181906905881) (840924489956235988740889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G014082P08LogY ^ 2) = (q11EdgeS001G014082P08LogY * q11EdgeS001G014082P08LogY) := pow_two q11EdgeS001G014082P08LogY
  have hBridge8 : (q11EdgeS001G014082P08LogY ^ 2) = N3.frac (33303431113181906905881) (840924489956235988740889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G014082P08LogH0 = N3.frac (164089107010148619527527391978809893524932759544722792204937561384207077995564098930688206349826177099367312827510483501228) (161899583641917939608829587546065017262693671371218285630620444745090607035097946720163002197634256205019789347896534527865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G014082P08LogH1 = N3.frac (197234035207024631925181997633198822808633130926250989132721137840710023167271106328938760896650369) (577577126991545829180396159190650353907542895442689582036461321460802808905979750718535119589112355) := rfl
  have hInt19 : (840924489956235988740889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (577577126991545829180396159190650353907542895442689582036461321460802808905979750718535119589112355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (161899583641917939608829587546065017262693671371218285630620444745090607035097946720163002197634256205019789347896534527865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (33303431113181906905881 : Int) * (197234035207024631925181997633198822808633130926250989132721137840710023167271106328938760896650369 : Int) * (161899583641917939608829587546065017262693671371218285630620444745090607035097946720163002197634256205019789347896534527865 : Int) = (2189523368230679918697804432744876262239088173504506574317116639116470960466152210525204152191920894347523479613948973363 : Int) * 840924489956235988740889 * 577577126991545829180396159190650353907542895442689582036461321460802808905979750718535119589112355 := rfl
  have hBridge23 : ((q11EdgeS001G014082P08LogY ^ 2) * q11EdgeS001G014082P08LogH1) = N3.frac (2189523368230679918697804432744876262239088173504506574317116639116470960466152210525204152191920894347523479613948973363) (161899583641917939608829587546065017262693671371218285630620444745090607035097946720163002197634256205019789347896534527865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (161899583641917939608829587546065017262693671371218285630620444745090607035097946720163002197634256205019789347896534527865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (161899583641917939608829587546065017262693671371218285630620444745090607035097946720163002197634256205019789347896534527865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 161899583641917939608829587546065017262693671371218285630620444745090607035097946720163002197634256205019789347896534527865 + (2189523368230679918697804432744876262239088173504506574317116639116470960466152210525204152191920894347523479613948973363 : Int) * 1) * (161899583641917939608829587546065017262693671371218285630620444745090607035097946720163002197634256205019789347896534527865 : Int) = (164089107010148619527527391978809893524932759544722792204937561384207077995564098930688206349826177099367312827510483501228 : Int) * 1 * 161899583641917939608829587546065017262693671371218285630620444745090607035097946720163002197634256205019789347896534527865 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G014082P08LogY ^ 2) * q11EdgeS001G014082P08LogH1)) = N3.frac (164089107010148619527527391978809893524932759544722792204937561384207077995564098930688206349826177099367312827510483501228) (161899583641917939608829587546065017262693671371218285630620444745090607035097946720163002197634256205019789347896534527865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (161899583641917939608829587546065017262693671371218285630620444745090607035097946720163002197634256205019789347896534527865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (161899583641917939608829587546065017262693671371218285630620444745090607035097946720163002197634256205019789347896534527865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (164089107010148619527527391978809893524932759544722792204937561384207077995564098930688206349826177099367312827510483501228 : Int) * 161899583641917939608829587546065017262693671371218285630620444745090607035097946720163002197634256205019789347896534527865 = (164089107010148619527527391978809893524932759544722792204937561384207077995564098930688206349826177099367312827510483501228 : Int) * 161899583641917939608829587546065017262693671371218285630620444745090607035097946720163002197634256205019789347896534527865 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G014082P08LogY ^ 2) * q11EdgeS001G014082P08LogH1)) = q11EdgeS001G014082P08LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G014082P08LogY ^ 2) 0 5 q11EdgeS001G014082P08LogH1 q11EdgeS001G014082P08LogH0 q11EdgeS001G014082P08LogH1_exact hBridge32
theorem q11EdgeS001G014082P08LogP0_exact : (q11EdgeS001G014082P08LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G014082P08LogP0 := by
  have hBridge1 : q11EdgeS001G014082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G014082P08LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G014082P08LogP1_exact : (q11EdgeS001G014082P08LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G014082P08LogP1 := by
  have hBridge1 : q11EdgeS001G014082P08LogP1 = N3.frac (33303431113181906905881) (840924489956235988740889) := rfl
  have hBridge2 : q11EdgeS001G014082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G014082P08LogY = N3.frac (-182492276859) (917019350917) := rfl
  have hInt4 : (917019350917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (917019350917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (840924489956235988740889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-182492276859 : Int) * (-182492276859 : Int) * (840924489956235988740889 : Int) = (33303431113181906905881 : Int) * 917019350917 * 917019350917 := rfl
  have hBridge8 : (q11EdgeS001G014082P08LogY * q11EdgeS001G014082P08LogY) = N3.frac (33303431113181906905881) (840924489956235988740889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G014082P08LogY ^ 2) = (q11EdgeS001G014082P08LogY * q11EdgeS001G014082P08LogY) := pow_two q11EdgeS001G014082P08LogY
  have hBridge10 : (q11EdgeS001G014082P08LogY ^ 2) = N3.frac (33303431113181906905881) (840924489956235988740889) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (840924489956235988740889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (840924489956235988740889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (33303431113181906905881 : Int) * (840924489956235988740889 : Int) = (33303431113181906905881 : Int) * 1 * 840924489956235988740889 := rfl
  have hBridge15 : (q11EdgeS001G014082P08LogP0 * (q11EdgeS001G014082P08LogY ^ 2)) = N3.frac (33303431113181906905881) (840924489956235988740889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (840924489956235988740889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (840924489956235988740889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (33303431113181906905881 : Int) * 840924489956235988740889 = (33303431113181906905881 : Int) * 840924489956235988740889 := rfl
  have hBridge19 : (q11EdgeS001G014082P08LogP0 * (q11EdgeS001G014082P08LogY ^ 2)) = q11EdgeS001G014082P08LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G014082P08LogY ^ 2) 0 q11EdgeS001G014082P08LogP0 q11EdgeS001G014082P08LogP1 q11EdgeS001G014082P08LogP0_exact hBridge19
theorem q11EdgeS001G014082P08LogP2_exact : (q11EdgeS001G014082P08LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G014082P08LogP2 := by
  have hBridge1 : q11EdgeS001G014082P08LogP2 = N3.frac (1109118523910452666987006806273513198992386161) (707153997808155642305070937624707594375580510321) := rfl
  have hBridge2 : q11EdgeS001G014082P08LogP1 = N3.frac (33303431113181906905881) (840924489956235988740889) := rfl
  have hBridge3 : q11EdgeS001G014082P08LogY = N3.frac (-182492276859) (917019350917) := rfl
  have hInt4 : (917019350917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (917019350917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (840924489956235988740889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-182492276859 : Int) * (-182492276859 : Int) * (840924489956235988740889 : Int) = (33303431113181906905881 : Int) * 917019350917 * 917019350917 := rfl
  have hBridge8 : (q11EdgeS001G014082P08LogY * q11EdgeS001G014082P08LogY) = N3.frac (33303431113181906905881) (840924489956235988740889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G014082P08LogY ^ 2) = (q11EdgeS001G014082P08LogY * q11EdgeS001G014082P08LogY) := pow_two q11EdgeS001G014082P08LogY
  have hBridge10 : (q11EdgeS001G014082P08LogY ^ 2) = N3.frac (33303431113181906905881) (840924489956235988740889) := hBridge9.trans hBridge8
  have hInt11 : (840924489956235988740889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (840924489956235988740889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (707153997808155642305070937624707594375580510321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (33303431113181906905881 : Int) * (33303431113181906905881 : Int) * (707153997808155642305070937624707594375580510321 : Int) = (1109118523910452666987006806273513198992386161 : Int) * 840924489956235988740889 * 840924489956235988740889 := rfl
  have hBridge15 : (q11EdgeS001G014082P08LogP1 * (q11EdgeS001G014082P08LogY ^ 2)) = N3.frac (1109118523910452666987006806273513198992386161) (707153997808155642305070937624707594375580510321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (707153997808155642305070937624707594375580510321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (707153997808155642305070937624707594375580510321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1109118523910452666987006806273513198992386161 : Int) * 707153997808155642305070937624707594375580510321 = (1109118523910452666987006806273513198992386161 : Int) * 707153997808155642305070937624707594375580510321 := rfl
  have hBridge19 : (q11EdgeS001G014082P08LogP1 * (q11EdgeS001G014082P08LogY ^ 2)) = q11EdgeS001G014082P08LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G014082P08LogY ^ 2) 1 q11EdgeS001G014082P08LogP1 q11EdgeS001G014082P08LogP2 q11EdgeS001G014082P08LogP1_exact hBridge19
theorem q11EdgeS001G014082P08LogP3_exact : (q11EdgeS001G014082P08LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G014082P08LogP3 := by
  have hBridge1 : q11EdgeS001G014082P08LogP3 = N3.frac (36937452357405760094588762800157793942097895890190346406424633912841) (594663114927336505824012723690258838696114656344714608218675100859215369) := rfl
  have hBridge2 : q11EdgeS001G014082P08LogP2 = N3.frac (1109118523910452666987006806273513198992386161) (707153997808155642305070937624707594375580510321) := rfl
  have hBridge3 : q11EdgeS001G014082P08LogY = N3.frac (-182492276859) (917019350917) := rfl
  have hInt4 : (917019350917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (917019350917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (840924489956235988740889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-182492276859 : Int) * (-182492276859 : Int) * (840924489956235988740889 : Int) = (33303431113181906905881 : Int) * 917019350917 * 917019350917 := rfl
  have hBridge8 : (q11EdgeS001G014082P08LogY * q11EdgeS001G014082P08LogY) = N3.frac (33303431113181906905881) (840924489956235988740889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G014082P08LogY ^ 2) = (q11EdgeS001G014082P08LogY * q11EdgeS001G014082P08LogY) := pow_two q11EdgeS001G014082P08LogY
  have hBridge10 : (q11EdgeS001G014082P08LogY ^ 2) = N3.frac (33303431113181906905881) (840924489956235988740889) := hBridge9.trans hBridge8
  have hInt11 : (707153997808155642305070937624707594375580510321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (840924489956235988740889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (594663114927336505824012723690258838696114656344714608218675100859215369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1109118523910452666987006806273513198992386161 : Int) * (33303431113181906905881 : Int) * (594663114927336505824012723690258838696114656344714608218675100859215369 : Int) = (36937452357405760094588762800157793942097895890190346406424633912841 : Int) * 707153997808155642305070937624707594375580510321 * 840924489956235988740889 := rfl
  have hBridge15 : (q11EdgeS001G014082P08LogP2 * (q11EdgeS001G014082P08LogY ^ 2)) = N3.frac (36937452357405760094588762800157793942097895890190346406424633912841) (594663114927336505824012723690258838696114656344714608218675100859215369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (594663114927336505824012723690258838696114656344714608218675100859215369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (594663114927336505824012723690258838696114656344714608218675100859215369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (36937452357405760094588762800157793942097895890190346406424633912841 : Int) * 594663114927336505824012723690258838696114656344714608218675100859215369 = (36937452357405760094588762800157793942097895890190346406424633912841 : Int) * 594663114927336505824012723690258838696114656344714608218675100859215369 := rfl
  have hBridge19 : (q11EdgeS001G014082P08LogP2 * (q11EdgeS001G014082P08LogY ^ 2)) = q11EdgeS001G014082P08LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G014082P08LogY ^ 2) 2 q11EdgeS001G014082P08LogP2 q11EdgeS001G014082P08LogP3 q11EdgeS001G014082P08LogP2_exact hBridge19
theorem q11EdgeS001G014082P08LogP4_exact : (q11EdgeS001G014082P08LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G014082P08LogP4 := by
  have hBridge1 : q11EdgeS001G014082P08LogP4 = N3.frac (1230143900081301364369003757153805699812794524315773807915354888197472162076936048544317921) (500066776616056994961381956009221085634236273110553750680918893039656111606908875080982787523041) := rfl
  have hBridge2 : q11EdgeS001G014082P08LogP3 = N3.frac (36937452357405760094588762800157793942097895890190346406424633912841) (594663114927336505824012723690258838696114656344714608218675100859215369) := rfl
  have hBridge3 : q11EdgeS001G014082P08LogY = N3.frac (-182492276859) (917019350917) := rfl
  have hInt4 : (917019350917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (917019350917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (840924489956235988740889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-182492276859 : Int) * (-182492276859 : Int) * (840924489956235988740889 : Int) = (33303431113181906905881 : Int) * 917019350917 * 917019350917 := rfl
  have hBridge8 : (q11EdgeS001G014082P08LogY * q11EdgeS001G014082P08LogY) = N3.frac (33303431113181906905881) (840924489956235988740889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G014082P08LogY ^ 2) = (q11EdgeS001G014082P08LogY * q11EdgeS001G014082P08LogY) := pow_two q11EdgeS001G014082P08LogY
  have hBridge10 : (q11EdgeS001G014082P08LogY ^ 2) = N3.frac (33303431113181906905881) (840924489956235988740889) := hBridge9.trans hBridge8
  have hInt11 : (594663114927336505824012723690258838696114656344714608218675100859215369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (840924489956235988740889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (500066776616056994961381956009221085634236273110553750680918893039656111606908875080982787523041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (36937452357405760094588762800157793942097895890190346406424633912841 : Int) * (33303431113181906905881 : Int) * (500066776616056994961381956009221085634236273110553750680918893039656111606908875080982787523041 : Int) = (1230143900081301364369003757153805699812794524315773807915354888197472162076936048544317921 : Int) * 594663114927336505824012723690258838696114656344714608218675100859215369 * 840924489956235988740889 := rfl
  have hBridge15 : (q11EdgeS001G014082P08LogP3 * (q11EdgeS001G014082P08LogY ^ 2)) = N3.frac (1230143900081301364369003757153805699812794524315773807915354888197472162076936048544317921) (500066776616056994961381956009221085634236273110553750680918893039656111606908875080982787523041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (500066776616056994961381956009221085634236273110553750680918893039656111606908875080982787523041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (500066776616056994961381956009221085634236273110553750680918893039656111606908875080982787523041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1230143900081301364369003757153805699812794524315773807915354888197472162076936048544317921 : Int) * 500066776616056994961381956009221085634236273110553750680918893039656111606908875080982787523041 = (1230143900081301364369003757153805699812794524315773807915354888197472162076936048544317921 : Int) * 500066776616056994961381956009221085634236273110553750680918893039656111606908875080982787523041 := rfl
  have hBridge19 : (q11EdgeS001G014082P08LogP3 * (q11EdgeS001G014082P08LogY ^ 2)) = q11EdgeS001G014082P08LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G014082P08LogY ^ 2) 3 q11EdgeS001G014082P08LogP3 q11EdgeS001G014082P08LogP4 q11EdgeS001G014082P08LogP3_exact hBridge19
theorem q11EdgeS001G014082P08LogP5_exact : (q11EdgeS001G014082P08LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G014082P08LogP5 := by
  have hBridge1 : q11EdgeS001G014082P08LogP5 = N3.frac (40968012635658546758308204894346218322908472150450783824053017286032474324926461545131162592858283360112688593401) (420518399069916726256700227392376668214788756808359183456156999337897680610644017454968836876972094039012439864666323449) := rfl
  have hBridge2 : q11EdgeS001G014082P08LogP4 = N3.frac (1230143900081301364369003757153805699812794524315773807915354888197472162076936048544317921) (500066776616056994961381956009221085634236273110553750680918893039656111606908875080982787523041) := rfl
  have hBridge3 : q11EdgeS001G014082P08LogY = N3.frac (-182492276859) (917019350917) := rfl
  have hInt4 : (917019350917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (917019350917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (840924489956235988740889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-182492276859 : Int) * (-182492276859 : Int) * (840924489956235988740889 : Int) = (33303431113181906905881 : Int) * 917019350917 * 917019350917 := rfl
  have hBridge8 : (q11EdgeS001G014082P08LogY * q11EdgeS001G014082P08LogY) = N3.frac (33303431113181906905881) (840924489956235988740889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G014082P08LogY ^ 2) = (q11EdgeS001G014082P08LogY * q11EdgeS001G014082P08LogY) := pow_two q11EdgeS001G014082P08LogY
  have hBridge10 : (q11EdgeS001G014082P08LogY ^ 2) = N3.frac (33303431113181906905881) (840924489956235988740889) := hBridge9.trans hBridge8
  have hInt11 : (500066776616056994961381956009221085634236273110553750680918893039656111606908875080982787523041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (840924489956235988740889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (420518399069916726256700227392376668214788756808359183456156999337897680610644017454968836876972094039012439864666323449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1230143900081301364369003757153805699812794524315773807915354888197472162076936048544317921 : Int) * (33303431113181906905881 : Int) * (420518399069916726256700227392376668214788756808359183456156999337897680610644017454968836876972094039012439864666323449 : Int) = (40968012635658546758308204894346218322908472150450783824053017286032474324926461545131162592858283360112688593401 : Int) * 500066776616056994961381956009221085634236273110553750680918893039656111606908875080982787523041 * 840924489956235988740889 := rfl
  have hBridge15 : (q11EdgeS001G014082P08LogP4 * (q11EdgeS001G014082P08LogY ^ 2)) = N3.frac (40968012635658546758308204894346218322908472150450783824053017286032474324926461545131162592858283360112688593401) (420518399069916726256700227392376668214788756808359183456156999337897680610644017454968836876972094039012439864666323449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (420518399069916726256700227392376668214788756808359183456156999337897680610644017454968836876972094039012439864666323449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (420518399069916726256700227392376668214788756808359183456156999337897680610644017454968836876972094039012439864666323449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (40968012635658546758308204894346218322908472150450783824053017286032474324926461545131162592858283360112688593401 : Int) * 420518399069916726256700227392376668214788756808359183456156999337897680610644017454968836876972094039012439864666323449 = (40968012635658546758308204894346218322908472150450783824053017286032474324926461545131162592858283360112688593401 : Int) * 420518399069916726256700227392376668214788756808359183456156999337897680610644017454968836876972094039012439864666323449 := rfl
  have hBridge19 : (q11EdgeS001G014082P08LogP4 * (q11EdgeS001G014082P08LogY ^ 2)) = q11EdgeS001G014082P08LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G014082P08LogY ^ 2) 4 q11EdgeS001G014082P08LogP4 q11EdgeS001G014082P08LogP5 q11EdgeS001G014082P08LogP4_exact hBridge19
theorem q11EdgeS001G014082P08LogP6_exact : (q11EdgeS001G014082P08LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G014082P08LogP6 := by
  have hBridge1 : q11EdgeS001G014082P08LogP6 = N3.frac (1364375386655620343773653120131165533371546593152110240090853934049985415240533966222053160813394845882526276161510317158826657984691281) (353624220255082625418326079524430969174018119333041997691245776266054915418429665883310049698972920735473133434604705960608718213474850325806161) := rfl
  have hBridge2 : q11EdgeS001G014082P08LogP5 = N3.frac (40968012635658546758308204894346218322908472150450783824053017286032474324926461545131162592858283360112688593401) (420518399069916726256700227392376668214788756808359183456156999337897680610644017454968836876972094039012439864666323449) := rfl
  have hBridge3 : q11EdgeS001G014082P08LogY = N3.frac (-182492276859) (917019350917) := rfl
  have hInt4 : (917019350917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (917019350917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (840924489956235988740889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-182492276859 : Int) * (-182492276859 : Int) * (840924489956235988740889 : Int) = (33303431113181906905881 : Int) * 917019350917 * 917019350917 := rfl
  have hBridge8 : (q11EdgeS001G014082P08LogY * q11EdgeS001G014082P08LogY) = N3.frac (33303431113181906905881) (840924489956235988740889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G014082P08LogY ^ 2) = (q11EdgeS001G014082P08LogY * q11EdgeS001G014082P08LogY) := pow_two q11EdgeS001G014082P08LogY
  have hBridge10 : (q11EdgeS001G014082P08LogY ^ 2) = N3.frac (33303431113181906905881) (840924489956235988740889) := hBridge9.trans hBridge8
  have hInt11 : (420518399069916726256700227392376668214788756808359183456156999337897680610644017454968836876972094039012439864666323449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (840924489956235988740889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (353624220255082625418326079524430969174018119333041997691245776266054915418429665883310049698972920735473133434604705960608718213474850325806161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (40968012635658546758308204894346218322908472150450783824053017286032474324926461545131162592858283360112688593401 : Int) * (33303431113181906905881 : Int) * (353624220255082625418326079524430969174018119333041997691245776266054915418429665883310049698972920735473133434604705960608718213474850325806161 : Int) = (1364375386655620343773653120131165533371546593152110240090853934049985415240533966222053160813394845882526276161510317158826657984691281 : Int) * 420518399069916726256700227392376668214788756808359183456156999337897680610644017454968836876972094039012439864666323449 * 840924489956235988740889 := rfl
  have hBridge15 : (q11EdgeS001G014082P08LogP5 * (q11EdgeS001G014082P08LogY ^ 2)) = N3.frac (1364375386655620343773653120131165533371546593152110240090853934049985415240533966222053160813394845882526276161510317158826657984691281) (353624220255082625418326079524430969174018119333041997691245776266054915418429665883310049698972920735473133434604705960608718213474850325806161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (353624220255082625418326079524430969174018119333041997691245776266054915418429665883310049698972920735473133434604705960608718213474850325806161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (353624220255082625418326079524430969174018119333041997691245776266054915418429665883310049698972920735473133434604705960608718213474850325806161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1364375386655620343773653120131165533371546593152110240090853934049985415240533966222053160813394845882526276161510317158826657984691281 : Int) * 353624220255082625418326079524430969174018119333041997691245776266054915418429665883310049698972920735473133434604705960608718213474850325806161 = (1364375386655620343773653120131165533371546593152110240090853934049985415240533966222053160813394845882526276161510317158826657984691281 : Int) * 353624220255082625418326079524430969174018119333041997691245776266054915418429665883310049698972920735473133434604705960608718213474850325806161 := rfl
  have hBridge19 : (q11EdgeS001G014082P08LogP5 * (q11EdgeS001G014082P08LogY ^ 2)) = q11EdgeS001G014082P08LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G014082P08LogY ^ 2) 5 q11EdgeS001G014082P08LogP5 q11EdgeS001G014082P08LogP6 q11EdgeS001G014082P08LogP5_exact hBridge19
def q11EdgeS001G014082P08LogPositive : QI := ⟨((159293203429 : Rat) / 549755813888), ((318586410377 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G014082P08LogPositive_exact : logPos q11EdgeS001G014082P08LogArgument q11EdgeS001G014082P08LogK = q11EdgeS001G014082P08LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G014082P08LogArgument q11EdgeS001G014082P08LogK q11EdgeS001G014082P08LogDown q11EdgeS001G014082P08LogUp q11EdgeS001G014082P08LogY q11EdgeS001G014082P08LogH0 q11EdgeS001G014082P08LogP6 q11EdgeS001G014082P08LogPositive
    q11EdgeS001G014082P08LogDown_exact q11EdgeS001G014082P08LogUp_exact q11EdgeS001G014082P08LogY_exact q11EdgeS001G014082P08LogH0_exact q11EdgeS001G014082P08LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G014082P08LogDown = N3.frac (367263537029) (549755813888) := rfl
  have hBridge5 : q11EdgeS001G014082P08LogUp = N3.frac (734527074059) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G014082P08LogY = N3.frac (-182492276859) (917019350917) := rfl
  have hBridge7 : q11EdgeS001G014082P08LogH0 = N3.frac (164089107010148619527527391978809893524932759544722792204937561384207077995564098930688206349826177099367312827510483501228) (161899583641917939608829587546065017262693671371218285630620444745090607035097946720163002197634256205019789347896534527865) := rfl
  have hBridge8 : q11EdgeS001G014082P08LogP6 = N3.frac (1364375386655620343773653120131165533371546593152110240090853934049985415240533966222053160813394845882526276161510317158826657984691281) (353624220255082625418326079524430969174018119333041997691245776266054915418429665883310049698972920735473133434604705960608718213474850325806161) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (367263537029 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 367263537028 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G014082P08LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (917019350917 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 917019350916 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-182492276859 : Int) * 1 < (0 : Int) * 917019350917 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 182492276858 rfl
  have hBridge16 : q11EdgeS001G014082P08LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G014082P08LogY) = N3.frac (182492276859) (917019350917) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-182492276859) (917019350917))
  have hInt18 : (917019350917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (161899583641917939608829587546065017262693671371218285630620444745090607035097946720163002197634256205019789347896534527865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (148465051105044139933066913253557368967715750599838297644513068260132851985679032938843325311712610178091326904948150792016441349802205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-182492276859 : Int) * (164089107010148619527527391978809893524932759544722792204937561384207077995564098930688206349826177099367312827510483501228 : Int) * (148465051105044139933066913253557368967715750599838297644513068260132851985679032938843325311712610178091326904948150792016441349802205 : Int) = (-29944994746042119597554182588703190950480340574194426587470992518935025347753890315940018004598600517743305206252905266831051842482852 : Int) * 917019350917 * 161899583641917939608829587546065017262693671371218285630620444745090607035097946720163002197634256205019789347896534527865 := rfl
  have hBridge22 : (q11EdgeS001G014082P08LogY * q11EdgeS001G014082P08LogH0) = N3.frac (-29944994746042119597554182588703190950480340574194426587470992518935025347753890315940018004598600517743305206252905266831051842482852) (148465051105044139933066913253557368967715750599838297644513068260132851985679032938843325311712610178091326904948150792016441349802205) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (148465051105044139933066913253557368967715750599838297644513068260132851985679032938843325311712610178091326904948150792016441349802205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (148465051105044139933066913253557368967715750599838297644513068260132851985679032938843325311712610178091326904948150792016441349802205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-29944994746042119597554182588703190950480340574194426587470992518935025347753890315940018004598600517743305206252905266831051842482852 : Int) * (148465051105044139933066913253557368967715750599838297644513068260132851985679032938843325311712610178091326904948150792016441349802205 : Int) = (-59889989492084239195108365177406381900960681148388853174941985037870050695507780631880036009197201035486610412505810533662103684965704 : Int) * 1 * 148465051105044139933066913253557368967715750599838297644513068260132851985679032938843325311712610178091326904948150792016441349802205 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G014082P08LogY * q11EdgeS001G014082P08LogH0)) = N3.frac (-59889989492084239195108365177406381900960681148388853174941985037870050695507780631880036009197201035486610412505810533662103684965704) (148465051105044139933066913253557368967715750599838297644513068260132851985679032938843325311712610178091326904948150792016441349802205) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (917019350917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (353624220255082625418326079524430969174018119333041997691245776266054915418429665883310049698972920735473133434604705960608718213474850325806161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (324280252926846113331317627042147011395731331411583221673927214324615482437285707667730161238415159014403263079093338326471047746332063088874491734979599637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (182492276859 : Int) * (1364375386655620343773653120131165533371546593152110240090853934049985415240533966222053160813394845882526276161510317158826657984691281 : Int) * (324280252926846113331317627042147011395731331411583221673927214324615482437285707667730161238415159014403263079093338326471047746332063088874491734979599637 : Int) = (248987970801162641864334262028805846910398684590533135434749077446379265542987602642788279694574101850477621379608632598533492744531984235895366379 : Int) * 917019350917 * 353624220255082625418326079524430969174018119333041997691245776266054915418429665883310049698972920735473133434604705960608718213474850325806161 := rfl
  have hBridge32 : ((-q11EdgeS001G014082P08LogY) * q11EdgeS001G014082P08LogP6) = N3.frac (248987970801162641864334262028805846910398684590533135434749077446379265542987602642788279694574101850477621379608632598533492744531984235895366379) (324280252926846113331317627042147011395731331411583221673927214324615482437285707667730161238415159014403263079093338326471047746332063088874491734979599637) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (917019350917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (917019350917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (840924489956235988740889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-182492276859 : Int) * (-182492276859 : Int) * (840924489956235988740889 : Int) = (33303431113181906905881 : Int) * 917019350917 * 917019350917 := rfl
  have hBridge37 : (q11EdgeS001G014082P08LogY * q11EdgeS001G014082P08LogY) = N3.frac (33303431113181906905881) (840924489956235988740889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G014082P08LogY ^ 2) = (q11EdgeS001G014082P08LogY * q11EdgeS001G014082P08LogY) := pow_two q11EdgeS001G014082P08LogY
  have hBridge39 : (q11EdgeS001G014082P08LogY ^ 2) = N3.frac (33303431113181906905881) (840924489956235988740889) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (840924489956235988740889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (840924489956235988740889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 840924489956235988740889 - (33303431113181906905881 : Int) * 1) * (840924489956235988740889 : Int) = (807621058843054081835008 : Int) * 1 * 840924489956235988740889 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G014082P08LogY ^ 2)) = N3.frac (807621058843054081835008) (840924489956235988740889) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (324280252926846113331317627042147011395731331411583221673927214324615482437285707667730161238415159014403263079093338326471047746332063088874491734979599637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (840924489956235988740889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (311437666947126973437387212767428700911994356157370111456485247608425765806019844158280962157316064373556587915019854844938121119953229840054161367959076864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (807621058843054081835008 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (248987970801162641864334262028805846910398684590533135434749077446379265542987602642788279694574101850477621379608632598533492744531984235895366379 : Int) * 840924489956235988740889 * (311437666947126973437387212767428700911994356157370111456485247608425765806019844158280962157316064373556587915019854844938121119953229840054161367959076864 : Int) = (248987970801162641864334262028805846910398684590533135434749077446379265542987602642788279694574101850477621379608632598533492744531984235895366379 : Int) * 324280252926846113331317627042147011395731331411583221673927214324615482437285707667730161238415159014403263079093338326471047746332063088874491734979599637 * (807621058843054081835008 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G014082P08LogY) * q11EdgeS001G014082P08LogP6) / ((1 : Rat) - (q11EdgeS001G014082P08LogY ^ 2))) = N3.frac (248987970801162641864334262028805846910398684590533135434749077446379265542987602642788279694574101850477621379608632598533492744531984235895366379) (311437666947126973437387212767428700911994356157370111456485247608425765806019844158280962157316064373556587915019854844938121119953229840054161367959076864) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (311437666947126973437387212767428700911994356157370111456485247608425765806019844158280962157316064373556587915019854844938121119953229840054161367959076864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (155718833473563486718693606383714350455997178078685055728242623804212882903009922079140481078658032186778293957509927422469060559976614920027080683979538432 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (248987970801162641864334262028805846910398684590533135434749077446379265542987602642788279694574101850477621379608632598533492744531984235895366379 : Int) * (155718833473563486718693606383714350455997178078685055728242623804212882903009922079140481078658032186778293957509927422469060559976614920027080683979538432 : Int) = (248987970801162641864334262028805846910398684590533135434749077446379265542987602642788279694574101850477621379608632598533492744531984235895366379 : Int) * 1 * 311437666947126973437387212767428700911994356157370111456485247608425765806019844158280962157316064373556587915019854844938121119953229840054161367959076864 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G014082P08LogY) * q11EdgeS001G014082P08LogP6) / ((1 : Rat) - (q11EdgeS001G014082P08LogY ^ 2)))) = N3.frac (248987970801162641864334262028805846910398684590533135434749077446379265542987602642788279694574101850477621379608632598533492744531984235895366379) (155718833473563486718693606383714350455997178078685055728242623804212882903009922079140481078658032186778293957509927422469060559976614920027080683979538432) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS001G014082P08LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS001G014082P08LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS001G014082P08LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G014082P08LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((734527074059 : Int) * 549755813888 - (367263537029 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS001G014082P08LogUp - q11EdgeS001G014082P08LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (734527074058 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (367263537029 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (734527074058 : Int) = (1 : Int) * 1099511627776 * (367263537029 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G014082P08LogUp - q11EdgeS001G014082P08LogDown) / q11EdgeS001G014082P08LogDown) = N3.frac (1) (734527074058) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (148465051105044139933066913253557368967715750599838297644513068260132851985679032938843325311712610178091326904948150792016441349802205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (155718833473563486718693606383714350455997178078685055728242623804212882903009922079140481078658032186778293957509927422469060559976614920027080683979538432 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (59951750887321942386697038457730024925558913560293746455373410164621959917658820000469085215283342391909643173641322057650588315590996744210426063332122296320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-59889989492084239195108365177406381900960681148388853174941985037870050695507780631880036009197201035486610412505810533662103684965704 : Int) * 155718833473563486718693606383714350455997178078685055728242623804212882903009922079140481078658032186778293957509927422469060559976614920027080683979538432 - (248987970801162641864334262028805846910398684590533135434749077446379265542987602642788279694574101850477621379608632598533492744531984235895366379 : Int) * 148465051105044139933066913253557368967715750599838297644513068260132851985679032938843325311712610178091326904948150792016441349802205) * (59951750887321942386697038457730024925558913560293746455373410164621959917658820000469085215283342391909643173641322057650588315590996744210426063332122296320 : Int) = (-24184208459708596751565537969893610255433101846787317966155092509030048489625453469138917682943350272792994622880838384001050243685383100116030418826649338731 : Int) * 148465051105044139933066913253557368967715750599838297644513068260132851985679032938843325311712610178091326904948150792016441349802205 * 155718833473563486718693606383714350455997178078685055728242623804212882903009922079140481078658032186778293957509927422469060559976614920027080683979538432 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G014082P08LogY * q11EdgeS001G014082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS001G014082P08LogY) * q11EdgeS001G014082P08LogP6) / ((1 : Rat) - (q11EdgeS001G014082P08LogY ^ 2))))) = N3.frac (-24184208459708596751565537969893610255433101846787317966155092509030048489625453469138917682943350272792994622880838384001050243685383100116030418826649338731) (59951750887321942386697038457730024925558913560293746455373410164621959917658820000469085215283342391909643173641322057650588315590996744210426063332122296320) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G014082P08LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (59951750887321942386697038457730024925558913560293746455373410164621959917658820000469085215283342391909643173641322057650588315590996744210426063332122296320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (5717444504482454527539924474499704830699817043332457204377499596082874290243036270186337014702162017050709073413974958195742446478938745900194746335232000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-24184208459708596751565537969893610255433101846787317966155092509030048489625453469138917682943350272792994622880838384001050243685383100116030418826649338731 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 59951750887321942386697038457730024925558913560293746455373410164621959917658820000469085215283342391909643173641322057650588315590996744210426063332122296320) * (5717444504482454527539924474499704830699817043332457204377499596082874290243036270186337014702162017050709073413974958195742446478938745900194746335232000000000000000000000 : Int) = (1656644691226082522066914852490046156587501172426916180248548654358407013919495207714106294499565259280052239484662280664625588489110194489316296646772314049552806362932869 : Int) * 59951750887321942386697038457730024925558913560293746455373410164621959917658820000469085215283342391909643173641322057650588315590996744210426063332122296320 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G014082P08LogY * q11EdgeS001G014082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS001G014082P08LogY) * q11EdgeS001G014082P08LogP6) / ((1 : Rat) - (q11EdgeS001G014082P08LogY ^ 2))))) + ((q11EdgeS001G014082P08LogK : Rat) * L2.lo)) = N3.frac (1656644691226082522066914852490046156587501172426916180248548654358407013919495207714106294499565259280052239484662280664625588489110194489316296646772314049552806362932869) (5717444504482454527539924474499704830699817043332457204377499596082874290243036270186337014702162017050709073413974958195742446478938745900194746335232000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (148465051105044139933066913253557368967715750599838297644513068260132851985679032938843325311712610178091326904948150792016441349802205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (155718833473563486718693606383714350455997178078685055728242623804212882903009922079140481078658032186778293957509927422469060559976614920027080683979538432 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (59951750887321942386697038457730024925558913560293746455373410164621959917658820000469085215283342391909643173641322057650588315590996744210426063332122296320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-59889989492084239195108365177406381900960681148388853174941985037870050695507780631880036009197201035486610412505810533662103684965704 : Int) * 155718833473563486718693606383714350455997178078685055728242623804212882903009922079140481078658032186778293957509927422469060559976614920027080683979538432 + (248987970801162641864334262028805846910398684590533135434749077446379265542987602642788279694574101850477621379608632598533492744531984235895366379 : Int) * 148465051105044139933066913253557368967715750599838297644513068260132851985679032938843325311712610178091326904948150792016441349802205) * (59951750887321942386697038457730024925558913560293746455373410164621959917658820000469085215283342391909643173641322057650588315590996744210426063332122296320 : Int) = (-24184208267987859234670303734356228493252599725780330831444578224273258855913419001038463647996374907970936198013069921702403142814593686826402557187217226901 : Int) * 148465051105044139933066913253557368967715750599838297644513068260132851985679032938843325311712610178091326904948150792016441349802205 * 155718833473563486718693606383714350455997178078685055728242623804212882903009922079140481078658032186778293957509927422469060559976614920027080683979538432 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G014082P08LogY * q11EdgeS001G014082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS001G014082P08LogY) * q11EdgeS001G014082P08LogP6) / ((1 : Rat) - (q11EdgeS001G014082P08LogY ^ 2))))) = N3.frac (-24184208267987859234670303734356228493252599725780330831444578224273258855913419001038463647996374907970936198013069921702403142814593686826402557187217226901) (59951750887321942386697038457730024925558913560293746455373410164621959917658820000469085215283342391909643173641322057650588315590996744210426063332122296320) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (59951750887321942386697038457730024925558913560293746455373410164621959917658820000469085215283342391909643173641322057650588315590996744210426063332122296320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (734527074058 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (59951750887321942386697038457730024925558913560293746455373410164621959917658820000469085215283342391909643173641322057650588315590996744210426063332122296320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-24184208267987859234670303734356228493252599725780330831444578224273258855913419001038463647996374907970936198013069921702403142814593686826402557187217226901 : Int) * 734527074058 + (1 : Int) * 59951750887321942386697038457730024925558913560293746455373410164621959917658820000469085215283342391909643173641322057650588315590996744210426063332122296320) * (59951750887321942386697038457730024925558913560293746455373410164621959917658820000469085215283342391909643173641322057650588315590996744210426063332122296320 : Int) = (-24184208267906239709666126679425160330512926400292184344577327296750507180774617564892070034322744335134879280705460451653379500161488136299464628669625203861 : Int) * 59951750887321942386697038457730024925558913560293746455373410164621959917658820000469085215283342391909643173641322057650588315590996744210426063332122296320 * 734527074058 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G014082P08LogY * q11EdgeS001G014082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS001G014082P08LogY) * q11EdgeS001G014082P08LogP6) / ((1 : Rat) - (q11EdgeS001G014082P08LogY ^ 2))))) + ((q11EdgeS001G014082P08LogUp - q11EdgeS001G014082P08LogDown) / q11EdgeS001G014082P08LogDown)) = N3.frac (-24184208267906239709666126679425160330512926400292184344577327296750507180774617564892070034322744335134879280705460451653379500161488136299464628669625203861) (59951750887321942386697038457730024925558913560293746455373410164621959917658820000469085215283342391909643173641322057650588315590996744210426063332122296320) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G014082P08LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (59951750887321942386697038457730024925558913560293746455373410164621959917658820000469085215283342391909643173641322057650588315590996744210426063332122296320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (5717444504482454527539924474499704830699817043332457204377499596082874290243036270186337014702162017050709073413974958195742446478938745900194746335232000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-24184208267906239709666126679425160330512926400292184344577327296750507180774617564892070034322744335134879280705460451653379500161488136299464628669625203861 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 59951750887321942386697038457730024925558913560293746455373410164621959917658820000469085215283342391909643173641322057650588315590996744210426063332122296320) * (5717444504482454527539924474499704830699817043332457204377499596082874290243036270186337014702162017050709073413974958195742446478938745900194746335232000000000000000000000 : Int) = (1656644709517780695776723492145709824963171842454922127981791082741264818723935640683339770045282952385614871796546328624866943116484489330531084937999190462346006480361851 : Int) * 59951750887321942386697038457730024925558913560293746455373410164621959917658820000469085215283342391909643173641322057650588315590996744210426063332122296320 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G014082P08LogY * q11EdgeS001G014082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS001G014082P08LogY) * q11EdgeS001G014082P08LogP6) / ((1 : Rat) - (q11EdgeS001G014082P08LogY ^ 2))))) + ((q11EdgeS001G014082P08LogUp - q11EdgeS001G014082P08LogDown) / q11EdgeS001G014082P08LogDown)) + ((q11EdgeS001G014082P08LogK : Rat) * L2.hi)) = N3.frac (1656644709517780695776723492145709824963171842454922127981791082741264818723935640683339770045282952385614871796546328624866943116484489330531084937999190462346006480361851) (5717444504482454527539924474499704830699817043332457204377499596082874290243036270186337014702162017050709073413974958195742446478938745900194746335232000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (5717444504482454527539924474499704830699817043332457204377499596082874290243036270186337014702162017050709073413974958195742446478938745900194746335232000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (318586406858 : Int) * 5717444504482454527539924474499704830699817043332457204377499596082874290243036270186337014702162017050709073413974958195742446478938745900194746335232000000000000000000000 ≤ (1656644691226082522066914852490046156587501172426916180248548654358407013919495207714106294499565259280052239484662280664625588489110194489316296646772314049552806362932869 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3375436232178444984166767272656078038150230670310606276757241067523732779133064263696517498998593602038386504418707283924009563364383450026391105253024448977249023603769344 rfl
  have hInt115 : (1656644691226082522066914852490046156587501172426916180248548654358407013919495207714106294499565259280052239484662280664625588489110194489316296646772314049552806362932869 : Int) * 1099511627776 < ((318586406858 : Int)+1) * 5717444504482454527539924474499704830699817043332457204377499596082874290243036270186337014702162017050709073413974958195742446478938745900194746335232000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2342008272304009543373157201843626792549586373021850927620258528559141511109972006489819515703568415012322568995267674271732883114555295873803641082207551022750976396230655 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G014082P08LogY * q11EdgeS001G014082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS001G014082P08LogY) * q11EdgeS001G014082P08LogP6) / ((1 : Rat) - (q11EdgeS001G014082P08LogY ^ 2))))) + ((q11EdgeS001G014082P08LogK : Rat) * L2.lo))) = N3.frac (318586406858) 1099511627776 := root129_rdn_cert (318586406858 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (5717444504482454527539924474499704830699817043332457204377499596082874290243036270186337014702162017050709073413974958195742446478938745900194746335232000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((318586410377 : Int)-1) * 5717444504482454527539924474499704830699817043332457204377499596082874290243036270186337014702162017050709073413974958195742446478938745900194746335232000000000000000000000 < (1656644709517780695776723492145709824963171842454922127981791082741264818723935640683339770045282952385614871796546328624866943116484489330531084937999190462346006480361851 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1340503225861523143979450136011595914387267326313121134376750343248353510963581372424850429453400071202869916187828707477663700142106700471361922657079620955703370502373375 rfl
  have hInt119 : (1656644709517780695776723492145709824963171842454922127981791082741264818723935640683339770045282952385614871796546328624866943116484489330531084937999190462346006480361851 : Int) * 1099511627776 ≤ (318586410377 : Int) * 5717444504482454527539924474499704830699817043332457204377499596082874290243036270186337014702162017050709073413974958195742446478938745900194746335232000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4376941278620931383560474338488108916312549717019336070000749252834520779279454897761486585248761945847839157226146250718078746336832045428832823678152379044296629497626624 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G014082P08LogY * q11EdgeS001G014082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS001G014082P08LogY) * q11EdgeS001G014082P08LogP6) / ((1 : Rat) - (q11EdgeS001G014082P08LogY ^ 2))))) + ((q11EdgeS001G014082P08LogUp - q11EdgeS001G014082P08LogDown) / q11EdgeS001G014082P08LogDown)) + ((q11EdgeS001G014082P08LogK : Rat) * L2.hi))) = N3.frac (318586410377) 1099511627776 := root129_rup_cert (318586410377 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G014082P08LogPositive.lo = N3.frac (159293203429) (549755813888) := rfl
  have hBridge122 : q11EdgeS001G014082P08LogPositive.hi = N3.frac (318586410377) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (318586406858 : Int) * 549755813888 = (159293203429 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G014082P08LogY * q11EdgeS001G014082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS001G014082P08LogY) * q11EdgeS001G014082P08LogP6) / ((1 : Rat) - (q11EdgeS001G014082P08LogY ^ 2))))) + ((q11EdgeS001G014082P08LogK : Rat) * L2.lo))) = q11EdgeS001G014082P08LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (318586410377 : Int) * 1099511627776 = (318586410377 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G014082P08LogY * q11EdgeS001G014082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS001G014082P08LogY) * q11EdgeS001G014082P08LogP6) / ((1 : Rat) - (q11EdgeS001G014082P08LogY ^ 2))))) + ((q11EdgeS001G014082P08LogUp - q11EdgeS001G014082P08LogDown) / q11EdgeS001G014082P08LogDown)) + ((q11EdgeS001G014082P08LogK : Rat) * L2.hi))) = q11EdgeS001G014082P08LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G014082P08LogValue : QI := ⟨((159293203429 : Rat) / 549755813888), ((318586410377 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G014082P08LogValue_exact : logI q11EdgeS001G014082P08LogArgument = q11EdgeS001G014082P08LogValue := by
  refine q11LogI082_exact q11EdgeS001G014082P08LogArgument q11EdgeS001G014082P08LogK q11EdgeS001G014082P08LogPositive q11EdgeS001G014082P08LogValue q11EdgeS001G014082P08LogK_exact q11EdgeS001G014082P08LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G014082P08LogArgument = N3.frac (209496199969624264929500317554953747521) (156797152873339593881901886338025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (156797152873339593881901886338025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 156797152873339593881901886338024999999 rfl
  have hInt7 : (0 : Int) * 156797152873339593881901886338025000000 < (209496199969624264929500317554953747521 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 209496199969624264929500317554953747520 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G014082P08LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G014082P08LogPositive.lo = N3.frac (159293203429) (549755813888) := rfl
  have hBridge10 : q11EdgeS001G014082P08LogPositive.hi = N3.frac (318586410377) (1099511627776) := rfl
  have hBridge11 : q11EdgeS001G014082P08LogValue.lo = N3.frac (159293203429) (549755813888) := rfl
  have hBridge12 : q11EdgeS001G014082P08LogValue.hi = N3.frac (318586410377) (1099511627776) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (159293203429 : Int) * 549755813888 = (159293203429 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS001G014082P08LogPositive.lo = q11EdgeS001G014082P08LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (318586410377 : Int) * 1099511627776 = (318586410377 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS001G014082P08LogPositive.hi = q11EdgeS001G014082P08LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G014082P08AtanMagnitude : Rat := ((14424381842945311711 : Rat) / 1197250357500000000)
def q11EdgeS001G014082P08AtanReduced : Rat := ((1197250357500000000 : Rat) / 14424381842945311711)
def q11EdgeS001G014082P08AtanRatio : Rat := ((1197250357500000000 : Rat) / 14424381842945311711)
def q11EdgeS001G014082P08AtanDown : Rat := ((91261497633 : Rat) / 1099511627776)
def q11EdgeS001G014082P08AtanUp : Rat := ((45630748817 : Rat) / 549755813888)
def q11EdgeS001G014082P08AtanIndex : Nat := 0
theorem q11EdgeS001G014082P08AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G014082P08AtanArgument = q11EdgeS001G014082P08AtanMagnitude := by
  have hBridge1 : q11EdgeS001G014082P08AtanArgument = N3.frac (14424381842945311711) (1197250357500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1197250357500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1197250357499999999 rfl
  have hInt5 : (0 : Int) * 1197250357500000000 ≤ (14424381842945311711 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14424381842945311711 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G014082P08AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G014082P08AtanMagnitude = N3.frac (14424381842945311711) (1197250357500000000) := rfl
  have hInt8 : (1197250357500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1197250357500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (14424381842945311711 : Int) * 1197250357500000000 = (14424381842945311711 : Int) * 1197250357500000000 := rfl
  have hBridge11 : q11EdgeS001G014082P08AtanArgument = q11EdgeS001G014082P08AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G014082P08AtanReduced_exact : q11AtanPArg082 q11EdgeS001G014082P08AtanMagnitude = q11EdgeS001G014082P08AtanReduced := by
  have hBridge1 : q11EdgeS001G014082P08AtanMagnitude = N3.frac (14424381842945311711) (1197250357500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1197250357500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1197250357499999999 rfl
  have hInt5 : (1 : Int) * 1197250357500000000 < (14424381842945311711 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13227131485445311710 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G014082P08AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1197250357500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (14424381842945311711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (14424381842945311711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1197250357500000000 * (14424381842945311711 : Int) = (1197250357500000000 : Int) * 1 * (14424381842945311711 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G014082P08AtanMagnitude) = N3.frac (1197250357500000000) (14424381842945311711) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G014082P08AtanReduced = N3.frac (1197250357500000000) (14424381842945311711) := rfl
  have hInt14 : (14424381842945311711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (14424381842945311711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1197250357500000000 : Int) * 14424381842945311711 = (1197250357500000000 : Int) * 14424381842945311711 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G014082P08AtanMagnitude) = q11EdgeS001G014082P08AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G014082P08AtanIndex_exact : atIdx q11EdgeS001G014082P08AtanReduced = q11EdgeS001G014082P08AtanIndex := by
  have hBridge1 : q11EdgeS001G014082P08AtanReduced = N3.frac (1197250357500000000) (14424381842945311711) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (14424381842945311711 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14424381842945311710 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (1197250357500000000 : Int) * 8 < (1 : Int) * 14424381842945311711 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4846378982945311710 rfl
  have hBridge13 : q11EdgeS001G014082P08AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G014082P08AtanIndex]
theorem q11EdgeS001G014082P08AtanRatio_exact : (q11EdgeS001G014082P08AtanReduced - (q11EdgeS001G014082P08AtanIndex : Rat) / 4) / (1 + q11EdgeS001G014082P08AtanReduced * ((q11EdgeS001G014082P08AtanIndex : Rat) / 4)) = q11EdgeS001G014082P08AtanRatio := by
  have hBridge1 : q11EdgeS001G014082P08AtanReduced = N3.frac (1197250357500000000) (14424381842945311711) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G014082P08AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G014082P08AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G014082P08AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G014082P08AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (14424381842945311711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14424381842945311711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1197250357500000000 : Int) * 1 - (0 : Int) * 14424381842945311711) * (14424381842945311711 : Int) = (1197250357500000000 : Int) * 14424381842945311711 * 1 := rfl
  have hBridge16 : (q11EdgeS001G014082P08AtanReduced - ((q11EdgeS001G014082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (1197250357500000000) (14424381842945311711) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (14424381842945311711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1197250357500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 14424381842945311711 * 1 := rfl
  have hBridge22 : (q11EdgeS001G014082P08AtanReduced * ((q11EdgeS001G014082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G014082P08AtanReduced * ((q11EdgeS001G014082P08AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (14424381842945311711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (14424381842945311711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1197250357500000000 : Int) * 1 * (14424381842945311711 : Int) = (1197250357500000000 : Int) * 14424381842945311711 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G014082P08AtanReduced - ((q11EdgeS001G014082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G014082P08AtanReduced * ((q11EdgeS001G014082P08AtanIndex : Rat) / (4 : Rat))))) = N3.frac (1197250357500000000) (14424381842945311711) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G014082P08AtanRatio = N3.frac (1197250357500000000) (14424381842945311711) := rfl
  have hInt35 : (14424381842945311711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (14424381842945311711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (1197250357500000000 : Int) * 14424381842945311711 = (1197250357500000000 : Int) * 14424381842945311711 := rfl
  have hBridge38 : ((q11EdgeS001G014082P08AtanReduced - ((q11EdgeS001G014082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G014082P08AtanReduced * ((q11EdgeS001G014082P08AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G014082P08AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G014082P08AtanDown_exact : rdn q11EdgeS001G014082P08AtanRatio = q11EdgeS001G014082P08AtanDown := by
  have hBridge1 : q11EdgeS001G014082P08AtanRatio = N3.frac (1197250357500000000) (14424381842945311711) := rfl
  have hInt2 : 0 < (14424381842945311711 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (91261497633 : Int) * 14424381842945311711 ≤ (1197250357500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12781187458126319937 rfl
  have hInt4 : (1197250357500000000 : Int) * 1099511627776 < ((91261497633 : Int)+1) * 14424381842945311711 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1643194384818991773 rfl
  have hBridge5 : (rdn q11EdgeS001G014082P08AtanRatio) = N3.frac (91261497633) 1099511627776 := root129_rdn_cert (91261497633 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G014082P08AtanDown = N3.frac (91261497633) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (91261497633 : Int) * 1099511627776 = (91261497633 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G014082P08AtanRatio) = q11EdgeS001G014082P08AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G014082P08AtanUp_exact : rup q11EdgeS001G014082P08AtanRatio = q11EdgeS001G014082P08AtanUp := by
  have hBridge1 : q11EdgeS001G014082P08AtanRatio = N3.frac (1197250357500000000) (14424381842945311711) := rfl
  have hInt2 : 0 < (14424381842945311711 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((91261497634 : Int)-1) * 14424381842945311711 < (1197250357500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12781187458126319936 rfl
  have hInt4 : (1197250357500000000 : Int) * 1099511627776 ≤ (91261497634 : Int) * 14424381842945311711 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1643194384818991774 rfl
  have hBridge5 : (rup q11EdgeS001G014082P08AtanRatio) = N3.frac (91261497634) 1099511627776 := root129_rup_cert (91261497634 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G014082P08AtanUp = N3.frac (45630748817) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (91261497634 : Int) * 549755813888 = (45630748817 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G014082P08AtanRatio) = q11EdgeS001G014082P08AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G014082P08AtanH0 : Rat := ((991892555320755908119279013022062786053066244399136984940373822584714541387541755320217588445567591155777950335793562843677 : Rat) / (385 * 2 ^ 400))
def q11EdgeS001G014082P08AtanH1 : Rat := ((818972373696291215872613426405388073138729417088871434341954781335071557603851983480891888416072041 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS001G014082P08AtanH2 : Rat := ((135381311732974323785955467025369487105303928629437791275548329438287609757 : Rat) / (385 * 2 ^ 240))
def q11EdgeS001G014082P08AtanH3 : Rat := ((15990859969965145221295413940603231214450007181191 : Rat) / (77 * 2 ^ 160))
def q11EdgeS001G014082P08AtanH4 : Rat := ((13223226067208958340343735 : Rat) / (99 * 2 ^ 80))
def q11EdgeS001G014082P08AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G014082P08AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G014082P08AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G014082P08AtanP1 : Rat := ((8328660950218064602689 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G014082P08AtanP2 : Rat := ((69366593223687274782033830760045911426030721 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G014082P08AtanP3 : Rat := ((577730836231785219080257773109032579081186958063561224587173208769 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G014082P08AtanP4 : Rat := ((4811724255460497348205005800539078966967993794907765995838028358008596094365837235779841 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G014082P08AtanP5 : Rat := ((40075219909670935269589602098443978618368164456440491623140028653621818136953523158260067982144123042740592449 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G014082P08AtanP6 : Rat := ((333772919133077832837085336491642514167120670894072763520168380482272975852210677666017882363593797051129141447502723608083658495361 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G014082P08AtanH6_exact : hsum (-q11EdgeS001G014082P08AtanDown ^ 2) 6 0 = q11EdgeS001G014082P08AtanH6 := by
  have hBridge1 : q11EdgeS001G014082P08AtanDown = N3.frac (91261497633) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (91261497633 : Int) * (91261497633 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8328660950218064602689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G014082P08AtanDown * q11EdgeS001G014082P08AtanDown) = N3.frac (8328660950218064602689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G014082P08AtanDown ^ 2) = (q11EdgeS001G014082P08AtanDown * q11EdgeS001G014082P08AtanDown) := pow_two q11EdgeS001G014082P08AtanDown
  have hBridge8 : (q11EdgeS001G014082P08AtanDown ^ 2) = N3.frac (8328660950218064602689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G014082P08AtanDown ^ 2)) = N3.frac (-8328660950218064602689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8328660950218064602689) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G014082P08AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G014082P08AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G014082P08AtanH5_exact : hsum (-q11EdgeS001G014082P08AtanDown ^ 2) 5 1 = q11EdgeS001G014082P08AtanH5 := by
  have hBridge1 : q11EdgeS001G014082P08AtanDown = N3.frac (91261497633) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (91261497633 : Int) * (91261497633 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8328660950218064602689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G014082P08AtanDown * q11EdgeS001G014082P08AtanDown) = N3.frac (8328660950218064602689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G014082P08AtanDown ^ 2) = (q11EdgeS001G014082P08AtanDown * q11EdgeS001G014082P08AtanDown) := pow_two q11EdgeS001G014082P08AtanDown
  have hBridge8 : (q11EdgeS001G014082P08AtanDown ^ 2) = N3.frac (8328660950218064602689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G014082P08AtanDown ^ 2)) = N3.frac (-8328660950218064602689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8328660950218064602689) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G014082P08AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G014082P08AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-8328660950218064602689 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G014082P08AtanDown ^ 2)) * q11EdgeS001G014082P08AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G014082P08AtanDown ^ 2)) * q11EdgeS001G014082P08AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G014082P08AtanDown ^ 2)) * q11EdgeS001G014082P08AtanH6)) = q11EdgeS001G014082P08AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G014082P08AtanDown ^ 2) 5 0 q11EdgeS001G014082P08AtanH6 q11EdgeS001G014082P08AtanH5 q11EdgeS001G014082P08AtanH6_exact hBridge33
private theorem root158SharedFracBridge_6df0724699b1fc0d : q11EdgeS001G014082P08AtanH4 = N3.frac (13223226067208958340343735) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G014082P08AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G014082P08AtanH4_exact : hsum (-q11EdgeS001G014082P08AtanDown ^ 2) 4 2 = q11EdgeS001G014082P08AtanH4 := by
  have hBridge1 : q11EdgeS001G014082P08AtanDown = N3.frac (91261497633) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (91261497633 : Int) * (91261497633 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8328660950218064602689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G014082P08AtanDown * q11EdgeS001G014082P08AtanDown) = N3.frac (8328660950218064602689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G014082P08AtanDown ^ 2) = (q11EdgeS001G014082P08AtanDown * q11EdgeS001G014082P08AtanDown) := pow_two q11EdgeS001G014082P08AtanDown
  have hBridge8 : (q11EdgeS001G014082P08AtanDown ^ 2) = N3.frac (8328660950218064602689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G014082P08AtanDown ^ 2)) = N3.frac (-8328660950218064602689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8328660950218064602689) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G014082P08AtanH4 = N3.frac (13223226067208958340343735) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_6df0724699b1fc0d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G014082P08AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-8328660950218064602689 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-8328660950218064602689 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G014082P08AtanDown ^ 2)) * q11EdgeS001G014082P08AtanH5) = N3.frac (-8328660950218064602689) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-8328660950218064602689 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13223226067208958340343735 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G014082P08AtanDown ^ 2)) * q11EdgeS001G014082P08AtanH5)) = N3.frac (13223226067208958340343735) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13223226067208958340343735 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13223226067208958340343735 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G014082P08AtanDown ^ 2)) * q11EdgeS001G014082P08AtanH5)) = q11EdgeS001G014082P08AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G014082P08AtanDown ^ 2) 4 1 q11EdgeS001G014082P08AtanH5 q11EdgeS001G014082P08AtanH4 q11EdgeS001G014082P08AtanH5_exact hBridge33
private theorem root158SharedFracBridge_c43f9fe8f577bdf8 : q11EdgeS001G014082P08AtanH3 = N3.frac (15990859969965145221295413940603231214450007181191) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G014082P08AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G014082P08AtanH3_exact : hsum (-q11EdgeS001G014082P08AtanDown ^ 2) 3 3 = q11EdgeS001G014082P08AtanH3 := by
  have hBridge1 : q11EdgeS001G014082P08AtanDown = N3.frac (91261497633) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (91261497633 : Int) * (91261497633 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8328660950218064602689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G014082P08AtanDown * q11EdgeS001G014082P08AtanDown) = N3.frac (8328660950218064602689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G014082P08AtanDown ^ 2) = (q11EdgeS001G014082P08AtanDown * q11EdgeS001G014082P08AtanDown) := pow_two q11EdgeS001G014082P08AtanDown
  have hBridge8 : (q11EdgeS001G014082P08AtanDown ^ 2) = N3.frac (8328660950218064602689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G014082P08AtanDown ^ 2)) = N3.frac (-8328660950218064602689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8328660950218064602689) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G014082P08AtanH3 = N3.frac (15990859969965145221295413940603231214450007181191) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c43f9fe8f577bdf8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G014082P08AtanH4 = N3.frac (13223226067208958340343735) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_6df0724699b1fc0d
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-8328660950218064602689 : Int) * (13223226067208958340343735 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-12236862953540982706445602753697428823607255935 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G014082P08AtanDown ^ 2)) * q11EdgeS001G014082P08AtanH4) = N3.frac (-12236862953540982706445602753697428823607255935) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-12236862953540982706445602753697428823607255935 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (15990859969965145221295413940603231214450007181191 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G014082P08AtanDown ^ 2)) * q11EdgeS001G014082P08AtanH4)) = N3.frac (15990859969965145221295413940603231214450007181191) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (15990859969965145221295413940603231214450007181191 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (15990859969965145221295413940603231214450007181191 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G014082P08AtanDown ^ 2)) * q11EdgeS001G014082P08AtanH4)) = q11EdgeS001G014082P08AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G014082P08AtanDown ^ 2) 3 2 q11EdgeS001G014082P08AtanH4 q11EdgeS001G014082P08AtanH3 q11EdgeS001G014082P08AtanH4_exact hBridge33
private theorem root158SharedFracBridge_5c550122a78bcfee : q11EdgeS001G014082P08AtanH2 = N3.frac (135381311732974323785955467025369487105303928629437791275548329438287609757) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G014082P08AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G014082P08AtanH2_exact : hsum (-q11EdgeS001G014082P08AtanDown ^ 2) 2 4 = q11EdgeS001G014082P08AtanH2 := by
  have hBridge1 : q11EdgeS001G014082P08AtanDown = N3.frac (91261497633) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (91261497633 : Int) * (91261497633 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8328660950218064602689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G014082P08AtanDown * q11EdgeS001G014082P08AtanDown) = N3.frac (8328660950218064602689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G014082P08AtanDown ^ 2) = (q11EdgeS001G014082P08AtanDown * q11EdgeS001G014082P08AtanDown) := pow_two q11EdgeS001G014082P08AtanDown
  have hBridge8 : (q11EdgeS001G014082P08AtanDown ^ 2) = N3.frac (8328660950218064602689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G014082P08AtanDown ^ 2)) = N3.frac (-8328660950218064602689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8328660950218064602689) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G014082P08AtanH2 = N3.frac (135381311732974323785955467025369487105303928629437791275548329438287609757) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_5c550122a78bcfee
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G014082P08AtanH3 = N3.frac (15990859969965145221295413940603231214450007181191) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c43f9fe8f577bdf8
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-8328660950218064602689 : Int) * (15990859969965145221295413940603231214450007181191 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-133182450992253918391688106367047722682466285996973699963069612248822599 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G014082P08AtanDown ^ 2)) * q11EdgeS001G014082P08AtanH3) = N3.frac (-133182450992253918391688106367047722682466285996973699963069612248822599) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-133182450992253918391688106367047722682466285996973699963069612248822599 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135381311732974323785955467025369487105303928629437791275548329438287609757 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G014082P08AtanDown ^ 2)) * q11EdgeS001G014082P08AtanH3)) = N3.frac (135381311732974323785955467025369487105303928629437791275548329438287609757) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135381311732974323785955467025369487105303928629437791275548329438287609757 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135381311732974323785955467025369487105303928629437791275548329438287609757 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G014082P08AtanDown ^ 2)) * q11EdgeS001G014082P08AtanH3)) = q11EdgeS001G014082P08AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G014082P08AtanDown ^ 2) 2 3 q11EdgeS001G014082P08AtanH3 q11EdgeS001G014082P08AtanH2 q11EdgeS001G014082P08AtanH3_exact hBridge33
private theorem root158SharedFracBridge_fe6068251eb6cf7e : q11EdgeS001G014082P08AtanH1 = N3.frac (818972373696291215872613426405388073138729417088871434341954781335071557603851983480891888416072041) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G014082P08AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G014082P08AtanH1_exact : hsum (-q11EdgeS001G014082P08AtanDown ^ 2) 1 5 = q11EdgeS001G014082P08AtanH1 := by
  have hBridge1 : q11EdgeS001G014082P08AtanDown = N3.frac (91261497633) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (91261497633 : Int) * (91261497633 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8328660950218064602689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G014082P08AtanDown * q11EdgeS001G014082P08AtanDown) = N3.frac (8328660950218064602689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G014082P08AtanDown ^ 2) = (q11EdgeS001G014082P08AtanDown * q11EdgeS001G014082P08AtanDown) := pow_two q11EdgeS001G014082P08AtanDown
  have hBridge8 : (q11EdgeS001G014082P08AtanDown ^ 2) = N3.frac (8328660950218064602689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G014082P08AtanDown ^ 2)) = N3.frac (-8328660950218064602689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8328660950218064602689) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G014082P08AtanH1 = N3.frac (818972373696291215872613426405388073138729417088871434341954781335071557603851983480891888416072041) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_fe6068251eb6cf7e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G014082P08AtanH2 = N3.frac (135381311732974323785955467025369487105303928629437791275548329438287609757) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_5c550122a78bcfee
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-8328660950218064602689 : Int) * (135381311732974323785955467025369487105303928629437791275548329438287609757 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-1127545044419721949823310156629830327770608006146627362552079225494345607231542759316171684836573 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G014082P08AtanDown ^ 2)) * q11EdgeS001G014082P08AtanH2) = N3.frac (-1127545044419721949823310156629830327770608006146627362552079225494345607231542759316171684836573) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-1127545044419721949823310156629830327770608006146627362552079225494345607231542759316171684836573 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (818972373696291215872613426405388073138729417088871434341954781335071557603851983480891888416072041 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G014082P08AtanDown ^ 2)) * q11EdgeS001G014082P08AtanH2)) = N3.frac (818972373696291215872613426405388073138729417088871434341954781335071557603851983480891888416072041) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (818972373696291215872613426405388073138729417088871434341954781335071557603851983480891888416072041 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (818972373696291215872613426405388073138729417088871434341954781335071557603851983480891888416072041 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G014082P08AtanDown ^ 2)) * q11EdgeS001G014082P08AtanH2)) = q11EdgeS001G014082P08AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G014082P08AtanDown ^ 2) 1 4 q11EdgeS001G014082P08AtanH2 q11EdgeS001G014082P08AtanH1 q11EdgeS001G014082P08AtanH2_exact hBridge33
private theorem root158SharedFracBridge_b1be62bcf8ebcc1e : q11EdgeS001G014082P08AtanH0 = N3.frac (991892555320755908119279013022062786053066244399136984940373822584714541387541755320217588445567591155777950335793562843677) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G014082P08AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G014082P08AtanH0_exact : hsum (-q11EdgeS001G014082P08AtanDown ^ 2) 0 6 = q11EdgeS001G014082P08AtanH0 := by
  have hBridge1 : q11EdgeS001G014082P08AtanDown = N3.frac (91261497633) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (91261497633 : Int) * (91261497633 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8328660950218064602689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G014082P08AtanDown * q11EdgeS001G014082P08AtanDown) = N3.frac (8328660950218064602689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G014082P08AtanDown ^ 2) = (q11EdgeS001G014082P08AtanDown * q11EdgeS001G014082P08AtanDown) := pow_two q11EdgeS001G014082P08AtanDown
  have hBridge8 : (q11EdgeS001G014082P08AtanDown ^ 2) = N3.frac (8328660950218064602689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G014082P08AtanDown ^ 2)) = N3.frac (-8328660950218064602689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8328660950218064602689) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G014082P08AtanH0 = N3.frac (991892555320755908119279013022062786053066244399136984940373822584714541387541755320217588445567591155777950335793562843677) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_b1be62bcf8ebcc1e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G014082P08AtanH1 = N3.frac (818972373696291215872613426405388073138729417088871434341954781335071557603851983480891888416072041) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_fe6068251eb6cf7e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-8328660950218064602689 : Int) * (818972373696291215872613426405388073138729417088871434341954781335071557603851983480891888416072041 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-2273647742703898898249868199096785563870485840114067499430029683434793088942104612195872567285473947044770873714222106083 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G014082P08AtanDown ^ 2)) * q11EdgeS001G014082P08AtanH1) = N3.frac (-2273647742703898898249868199096785563870485840114067499430029683434793088942104612195872567285473947044770873714222106083) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-2273647742703898898249868199096785563870485840114067499430029683434793088942104612195872567285473947044770873714222106083 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (991892555320755908119279013022062786053066244399136984940373822584714541387541755320217588445567591155777950335793562843677 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G014082P08AtanDown ^ 2)) * q11EdgeS001G014082P08AtanH1)) = N3.frac (991892555320755908119279013022062786053066244399136984940373822584714541387541755320217588445567591155777950335793562843677) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (991892555320755908119279013022062786053066244399136984940373822584714541387541755320217588445567591155777950335793562843677 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (991892555320755908119279013022062786053066244399136984940373822584714541387541755320217588445567591155777950335793562843677 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G014082P08AtanDown ^ 2)) * q11EdgeS001G014082P08AtanH1)) = q11EdgeS001G014082P08AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G014082P08AtanDown ^ 2) 0 5 q11EdgeS001G014082P08AtanH1 q11EdgeS001G014082P08AtanH0 q11EdgeS001G014082P08AtanH1_exact hBridge33
theorem q11EdgeS001G014082P08AtanP0_exact : (q11EdgeS001G014082P08AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G014082P08AtanP0 := by
  have hBridge1 : q11EdgeS001G014082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G014082P08AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_40e1fde750b8e477 : q11EdgeS001G014082P08AtanP1 = N3.frac (8328660950218064602689) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G014082P08AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G014082P08AtanP1_exact : (q11EdgeS001G014082P08AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G014082P08AtanP1 := by
  have hBridge1 : q11EdgeS001G014082P08AtanP1 = N3.frac (8328660950218064602689) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_40e1fde750b8e477
  have hBridge2 : q11EdgeS001G014082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G014082P08AtanDown = N3.frac (91261497633) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (91261497633 : Int) * (91261497633 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8328660950218064602689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G014082P08AtanDown * q11EdgeS001G014082P08AtanDown) = N3.frac (8328660950218064602689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G014082P08AtanDown ^ 2) = (q11EdgeS001G014082P08AtanDown * q11EdgeS001G014082P08AtanDown) := pow_two q11EdgeS001G014082P08AtanDown
  have hBridge10 : (q11EdgeS001G014082P08AtanDown ^ 2) = N3.frac (8328660950218064602689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (8328660950218064602689 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8328660950218064602689 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G014082P08AtanP0 * (q11EdgeS001G014082P08AtanDown ^ 2)) = N3.frac (8328660950218064602689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8328660950218064602689 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (8328660950218064602689 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G014082P08AtanP0 * (q11EdgeS001G014082P08AtanDown ^ 2)) = q11EdgeS001G014082P08AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G014082P08AtanDown ^ 2) 0 q11EdgeS001G014082P08AtanP0 q11EdgeS001G014082P08AtanP1 q11EdgeS001G014082P08AtanP0_exact hBridge19
private theorem root158SharedFracBridge_94586636efe4a3b2 : q11EdgeS001G014082P08AtanP2 = N3.frac (69366593223687274782033830760045911426030721) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G014082P08AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G014082P08AtanP2_exact : (q11EdgeS001G014082P08AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G014082P08AtanP2 := by
  have hBridge1 : q11EdgeS001G014082P08AtanP2 = N3.frac (69366593223687274782033830760045911426030721) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_94586636efe4a3b2
  have hBridge2 : q11EdgeS001G014082P08AtanP1 = N3.frac (8328660950218064602689) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_40e1fde750b8e477
  have hBridge3 : q11EdgeS001G014082P08AtanDown = N3.frac (91261497633) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (91261497633 : Int) * (91261497633 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8328660950218064602689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G014082P08AtanDown * q11EdgeS001G014082P08AtanDown) = N3.frac (8328660950218064602689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G014082P08AtanDown ^ 2) = (q11EdgeS001G014082P08AtanDown * q11EdgeS001G014082P08AtanDown) := pow_two q11EdgeS001G014082P08AtanDown
  have hBridge10 : (q11EdgeS001G014082P08AtanDown ^ 2) = N3.frac (8328660950218064602689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (8328660950218064602689 : Int) * (8328660950218064602689 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (69366593223687274782033830760045911426030721 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G014082P08AtanP1 * (q11EdgeS001G014082P08AtanDown ^ 2)) = N3.frac (69366593223687274782033830760045911426030721) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (69366593223687274782033830760045911426030721 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (69366593223687274782033830760045911426030721 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G014082P08AtanP1 * (q11EdgeS001G014082P08AtanDown ^ 2)) = q11EdgeS001G014082P08AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G014082P08AtanDown ^ 2) 1 q11EdgeS001G014082P08AtanP1 q11EdgeS001G014082P08AtanP2 q11EdgeS001G014082P08AtanP1_exact hBridge19
private theorem root158SharedFracBridge_adb754d3bf9a4f1c : q11EdgeS001G014082P08AtanP3 = N3.frac (577730836231785219080257773109032579081186958063561224587173208769) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G014082P08AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G014082P08AtanP3_exact : (q11EdgeS001G014082P08AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G014082P08AtanP3 := by
  have hBridge1 : q11EdgeS001G014082P08AtanP3 = N3.frac (577730836231785219080257773109032579081186958063561224587173208769) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_adb754d3bf9a4f1c
  have hBridge2 : q11EdgeS001G014082P08AtanP2 = N3.frac (69366593223687274782033830760045911426030721) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_94586636efe4a3b2
  have hBridge3 : q11EdgeS001G014082P08AtanDown = N3.frac (91261497633) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (91261497633 : Int) * (91261497633 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8328660950218064602689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G014082P08AtanDown * q11EdgeS001G014082P08AtanDown) = N3.frac (8328660950218064602689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G014082P08AtanDown ^ 2) = (q11EdgeS001G014082P08AtanDown * q11EdgeS001G014082P08AtanDown) := pow_two q11EdgeS001G014082P08AtanDown
  have hBridge10 : (q11EdgeS001G014082P08AtanDown ^ 2) = N3.frac (8328660950218064602689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (69366593223687274782033830760045911426030721 : Int) * (8328660950218064602689 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (577730836231785219080257773109032579081186958063561224587173208769 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G014082P08AtanP2 * (q11EdgeS001G014082P08AtanDown ^ 2)) = N3.frac (577730836231785219080257773109032579081186958063561224587173208769) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (577730836231785219080257773109032579081186958063561224587173208769 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (577730836231785219080257773109032579081186958063561224587173208769 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G014082P08AtanP2 * (q11EdgeS001G014082P08AtanDown ^ 2)) = q11EdgeS001G014082P08AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G014082P08AtanDown ^ 2) 2 q11EdgeS001G014082P08AtanP2 q11EdgeS001G014082P08AtanP3 q11EdgeS001G014082P08AtanP2_exact hBridge19
private theorem root158SharedFracBridge_35a1a3eac809176f : q11EdgeS001G014082P08AtanP4 = N3.frac (4811724255460497348205005800539078966967993794907765995838028358008596094365837235779841) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G014082P08AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G014082P08AtanP4_exact : (q11EdgeS001G014082P08AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G014082P08AtanP4 := by
  have hBridge1 : q11EdgeS001G014082P08AtanP4 = N3.frac (4811724255460497348205005800539078966967993794907765995838028358008596094365837235779841) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_35a1a3eac809176f
  have hBridge2 : q11EdgeS001G014082P08AtanP3 = N3.frac (577730836231785219080257773109032579081186958063561224587173208769) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_adb754d3bf9a4f1c
  have hBridge3 : q11EdgeS001G014082P08AtanDown = N3.frac (91261497633) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (91261497633 : Int) * (91261497633 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8328660950218064602689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G014082P08AtanDown * q11EdgeS001G014082P08AtanDown) = N3.frac (8328660950218064602689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G014082P08AtanDown ^ 2) = (q11EdgeS001G014082P08AtanDown * q11EdgeS001G014082P08AtanDown) := pow_two q11EdgeS001G014082P08AtanDown
  have hBridge10 : (q11EdgeS001G014082P08AtanDown ^ 2) = N3.frac (8328660950218064602689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (577730836231785219080257773109032579081186958063561224587173208769 : Int) * (8328660950218064602689 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (4811724255460497348205005800539078966967993794907765995838028358008596094365837235779841 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G014082P08AtanP3 * (q11EdgeS001G014082P08AtanDown ^ 2)) = N3.frac (4811724255460497348205005800539078966967993794907765995838028358008596094365837235779841) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4811724255460497348205005800539078966967993794907765995838028358008596094365837235779841 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (4811724255460497348205005800539078966967993794907765995838028358008596094365837235779841 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G014082P08AtanP3 * (q11EdgeS001G014082P08AtanDown ^ 2)) = q11EdgeS001G014082P08AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G014082P08AtanDown ^ 2) 3 q11EdgeS001G014082P08AtanP3 q11EdgeS001G014082P08AtanP4 q11EdgeS001G014082P08AtanP3_exact hBridge19
private theorem root158SharedFracBridge_8864064b58531c64 : q11EdgeS001G014082P08AtanP5 = N3.frac (40075219909670935269589602098443978618368164456440491623140028653621818136953523158260067982144123042740592449) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G014082P08AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G014082P08AtanP5_exact : (q11EdgeS001G014082P08AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G014082P08AtanP5 := by
  have hBridge1 : q11EdgeS001G014082P08AtanP5 = N3.frac (40075219909670935269589602098443978618368164456440491623140028653621818136953523158260067982144123042740592449) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_8864064b58531c64
  have hBridge2 : q11EdgeS001G014082P08AtanP4 = N3.frac (4811724255460497348205005800539078966967993794907765995838028358008596094365837235779841) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_35a1a3eac809176f
  have hBridge3 : q11EdgeS001G014082P08AtanDown = N3.frac (91261497633) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (91261497633 : Int) * (91261497633 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8328660950218064602689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G014082P08AtanDown * q11EdgeS001G014082P08AtanDown) = N3.frac (8328660950218064602689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G014082P08AtanDown ^ 2) = (q11EdgeS001G014082P08AtanDown * q11EdgeS001G014082P08AtanDown) := pow_two q11EdgeS001G014082P08AtanDown
  have hBridge10 : (q11EdgeS001G014082P08AtanDown ^ 2) = N3.frac (8328660950218064602689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4811724255460497348205005800539078966967993794907765995838028358008596094365837235779841 : Int) * (8328660950218064602689 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (40075219909670935269589602098443978618368164456440491623140028653621818136953523158260067982144123042740592449 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G014082P08AtanP4 * (q11EdgeS001G014082P08AtanDown ^ 2)) = N3.frac (40075219909670935269589602098443978618368164456440491623140028653621818136953523158260067982144123042740592449) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (40075219909670935269589602098443978618368164456440491623140028653621818136953523158260067982144123042740592449 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (40075219909670935269589602098443978618368164456440491623140028653621818136953523158260067982144123042740592449 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G014082P08AtanP4 * (q11EdgeS001G014082P08AtanDown ^ 2)) = q11EdgeS001G014082P08AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G014082P08AtanDown ^ 2) 4 q11EdgeS001G014082P08AtanP4 q11EdgeS001G014082P08AtanP5 q11EdgeS001G014082P08AtanP4_exact hBridge19
private theorem root158SharedFracBridge_dbadaa33ca7ce24a : q11EdgeS001G014082P08AtanP6 = N3.frac (333772919133077832837085336491642514167120670894072763520168380482272975852210677666017882363593797051129141447502723608083658495361) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G014082P08AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G014082P08AtanP6_exact : (q11EdgeS001G014082P08AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G014082P08AtanP6 := by
  have hBridge1 : q11EdgeS001G014082P08AtanP6 = N3.frac (333772919133077832837085336491642514167120670894072763520168380482272975852210677666017882363593797051129141447502723608083658495361) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_dbadaa33ca7ce24a
  have hBridge2 : q11EdgeS001G014082P08AtanP5 = N3.frac (40075219909670935269589602098443978618368164456440491623140028653621818136953523158260067982144123042740592449) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_8864064b58531c64
  have hBridge3 : q11EdgeS001G014082P08AtanDown = N3.frac (91261497633) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (91261497633 : Int) * (91261497633 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8328660950218064602689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G014082P08AtanDown * q11EdgeS001G014082P08AtanDown) = N3.frac (8328660950218064602689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G014082P08AtanDown ^ 2) = (q11EdgeS001G014082P08AtanDown * q11EdgeS001G014082P08AtanDown) := pow_two q11EdgeS001G014082P08AtanDown
  have hBridge10 : (q11EdgeS001G014082P08AtanDown ^ 2) = N3.frac (8328660950218064602689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (40075219909670935269589602098443978618368164456440491623140028653621818136953523158260067982144123042740592449 : Int) * (8328660950218064602689 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (333772919133077832837085336491642514167120670894072763520168380482272975852210677666017882363593797051129141447502723608083658495361 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G014082P08AtanP5 * (q11EdgeS001G014082P08AtanDown ^ 2)) = N3.frac (333772919133077832837085336491642514167120670894072763520168380482272975852210677666017882363593797051129141447502723608083658495361) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (333772919133077832837085336491642514167120670894072763520168380482272975852210677666017882363593797051129141447502723608083658495361 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (333772919133077832837085336491642514167120670894072763520168380482272975852210677666017882363593797051129141447502723608083658495361 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G014082P08AtanP5 * (q11EdgeS001G014082P08AtanDown ^ 2)) = q11EdgeS001G014082P08AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G014082P08AtanDown ^ 2) 5 q11EdgeS001G014082P08AtanP5 q11EdgeS001G014082P08AtanP6 q11EdgeS001G014082P08AtanP5_exact hBridge19
def q11EdgeS001G014082P08AtanSeries : QI := ⟨((1422640694554833150666964718157680347228999373475304263088101688644792518510363308800386770019387801743828866037452289209076636990244786577713104205462981646303 : Rat) / (5005 * 2 ^ 520)), ((1422640694570480956835977714895696410517609526137785824328236252345838927817148715540089528169096512444702256159678538429821362353679830234602911156968058972193 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS001G014082P08AtanShifted : QI := ⟨((1422640694554833150666964718157680347228999373475304263088101688644792518510363308800386770019387801743828866037452289209076636990244786577713104205462981646303 : Rat) / (5005 * 2 ^ 520)), ((1422640694570480956835977714895696410517609526137785824328236252345838927817148715540089528169096512444702256159678538429821362353679830234602911156968058972193 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS001G014082P08AtanPositive : QI := ⟨((487562459461397831549982613638273054396468022002696494642222226754544812732928464171084107608014641195345170952559876372813357961688406085172369740061800015666222957887749923 : Rat) / (95462799072265625 * 2 ^ 520)), ((487562459461696289768650765063833058007981563918799619143855267619376537247733945715059210361310003325568577126761893190667250201444436127688683213312218332156297736043888861 : Rat) / (95462799072265625 * 2 ^ 520))⟩
def q11EdgeS001G014082P08AtanValue : QI := ⟨((818028021319 : Rat) / 549755813888), ((102253502665 : Rat) / 68719476736)⟩
private theorem root158SharedFracBridge_8f7a14ab82dc40c3 : q11EdgeS001G014082P08AtanSeries.lo = N3.frac (1422640694554833150666964718157680347228999373475304263088101688644792518510363308800386770019387801743828866037452289209076636990244786577713104205462981646303) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G014082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_451f0e255007e09e : q11EdgeS001G014082P08AtanSeries.hi = N3.frac (1422640694570480956835977714895696410517609526137785824328236252345838927817148715540089528169096512444702256159678538429821362353679830234602911156968058972193) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G014082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G014082P08AtanSeries_exact : atser q11EdgeS001G014082P08AtanRatio = q11EdgeS001G014082P08AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G014082P08AtanRatio q11EdgeS001G014082P08AtanDown q11EdgeS001G014082P08AtanUp q11EdgeS001G014082P08AtanH0 q11EdgeS001G014082P08AtanP6 q11EdgeS001G014082P08AtanSeries
    q11EdgeS001G014082P08AtanDown_exact q11EdgeS001G014082P08AtanUp_exact q11EdgeS001G014082P08AtanH0_exact q11EdgeS001G014082P08AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G014082P08AtanDown = N3.frac (91261497633) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G014082P08AtanUp = N3.frac (45630748817) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G014082P08AtanH0 = N3.frac (991892555320755908119279013022062786053066244399136984940373822584714541387541755320217588445567591155777950335793562843677) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_b1be62bcf8ebcc1e
  have hBridge7 : q11EdgeS001G014082P08AtanP6 = N3.frac (333772919133077832837085336491642514167120670894072763520168380482272975852210677666017882363593797051129141447502723608083658495361) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_dbadaa33ca7ce24a
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (91261497633 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 91261497633 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G014082P08AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (91261497633 : Int) * (991892555320755908119279013022062786053066244399136984940373822584714541387541755320217588445567591155777950335793562843677 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (90521600089595486864598347128579559126159290475624039458378682255950088060819822438844702604970134869604541148843615790634865284516541 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G014082P08AtanDown * q11EdgeS001G014082P08AtanH0) = N3.frac (90521600089595486864598347128579559126159290475624039458378682255950088060819822438844702604970134869604541148843615790634865284516541) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (91261497633 : Int) * (333772919133077832837085336491642514167120670894072763520168380482272975852210677666017882363593797051129141447502723608083658495361 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (30460616469422883053466433110851041830944852073224793501725615403144398584196390917634616935860787754955104522188592004320180019440368242980513 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G014082P08AtanDown * q11EdgeS001G014082P08AtanP6) = N3.frac (30460616469422883053466433110851041830944852073224793501725615403144398584196390917634616935860787754955104522188592004320180019440368242980513) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (30460616469422883053466433110851041830944852073224793501725615403144398584196390917634616935860787754955104522188592004320180019440368242980513 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (30460616469422883053466433110851041830944852073224793501725615403144398584196390917634616935860787754955104522188592004320180019440368242980513 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G014082P08AtanDown * q11EdgeS001G014082P08AtanP6) / (13 : Rat)) = N3.frac (30460616469422883053466433110851041830944852073224793501725615403144398584196390917634616935860787754955104522188592004320180019440368242980513) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((90521600089595486864598347128579559126159290475624039458378682255950088060819822438844702604970134869604541148843615790634865284516541 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (30460616469422883053466433110851041830944852073224793501725615403144398584196390917634616935860787754955104522188592004320180019440368242980513 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1422640694554833150666964718157680347228999373475304263088101688644792518510363308800386770019387801743828866037452289209076636990244786577713104205462981646303 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G014082P08AtanDown * q11EdgeS001G014082P08AtanH0) - ((q11EdgeS001G014082P08AtanDown * q11EdgeS001G014082P08AtanP6) / (13 : Rat))) = N3.frac (1422640694554833150666964718157680347228999373475304263088101688644792518510363308800386770019387801743828866037452289209076636990244786577713104205462981646303) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((90521600089595486864598347128579559126159290475624039458378682255950088060819822438844702604970134869604541148843615790634865284516541 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (30460616469422883053466433110851041830944852073224793501725615403144398584196390917634616935860787754955104522188592004320180019440368242980513 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1422640694554856605341646173777631516382494728777514090624198071735788847234223729987296601240394380398869478844023604639558722206088113116328073289010076641313 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G014082P08AtanDown * q11EdgeS001G014082P08AtanH0) + ((q11EdgeS001G014082P08AtanDown * q11EdgeS001G014082P08AtanP6) / (13 : Rat))) = N3.frac (1422640694554856605341646173777631516382494728777514090624198071735788847234223729987296601240394380398869478844023604639558722206088113116328073289010076641313) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((45630748817 : Int) * 1099511627776 - (91261497633 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS001G014082P08AtanUp - q11EdgeS001G014082P08AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((1422640694554856605341646173777631516382494728777514090624198071735788847234223729987296601240394380398869478844023604639558722206088113116328073289010076641313 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1422640694570480956835977714895696410517609526137785824328236252345838927817148715540089528169096512444702256159678538429821362353679830234602911156968058972193 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G014082P08AtanDown * q11EdgeS001G014082P08AtanH0) + ((q11EdgeS001G014082P08AtanDown * q11EdgeS001G014082P08AtanP6) / (13 : Rat))) + (q11EdgeS001G014082P08AtanUp - q11EdgeS001G014082P08AtanDown)) = N3.frac (1422640694570480956835977714895696410517609526137785824328236252345838927817148715540089528169096512444702256159678538429821362353679830234602911156968058972193) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G014082P08AtanSeries.lo = N3.frac (1422640694554833150666964718157680347228999373475304263088101688644792518510363308800386770019387801743828866037452289209076636990244786577713104205462981646303) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8f7a14ab82dc40c3
  have hBridge52 : q11EdgeS001G014082P08AtanSeries.hi = N3.frac (1422640694570480956835977714895696410517609526137785824328236252345838927817148715540089528169096512444702256159678538429821362353679830234602911156968058972193) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_451f0e255007e09e
  have hInt53 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (1422640694554833150666964718157680347228999373475304263088101688644792518510363308800386770019387801743828866037452289209076636990244786577713104205462981646303 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1422640694554833150666964718157680347228999373475304263088101688644792518510363308800386770019387801743828866037452289209076636990244786577713104205462981646303 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G014082P08AtanDown * q11EdgeS001G014082P08AtanH0) - ((q11EdgeS001G014082P08AtanDown * q11EdgeS001G014082P08AtanP6) / (13 : Rat))) = q11EdgeS001G014082P08AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (1422640694570480956835977714895696410517609526137785824328236252345838927817148715540089528169096512444702256159678538429821362353679830234602911156968058972193 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1422640694570480956835977714895696410517609526137785824328236252345838927817148715540089528169096512444702256159678538429821362353679830234602911156968058972193 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G014082P08AtanDown * q11EdgeS001G014082P08AtanH0) + ((q11EdgeS001G014082P08AtanDown * q11EdgeS001G014082P08AtanP6) / (13 : Rat))) + (q11EdgeS001G014082P08AtanUp - q11EdgeS001G014082P08AtanDown)) = q11EdgeS001G014082P08AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_7706b5a2f06ed0d3 : q11EdgeS001G014082P08AtanShifted.lo = N3.frac (1422640694554833150666964718157680347228999373475304263088101688644792518510363308800386770019387801743828866037452289209076636990244786577713104205462981646303) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G014082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_569041a7a96182e2 : q11EdgeS001G014082P08AtanShifted.hi = N3.frac (1422640694570480956835977714895696410517609526137785824328236252345838927817148715540089528169096512444702256159678538429821362353679830234602911156968058972193) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G014082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G014082P08AtanShifted_exact : atanS q11EdgeS001G014082P08AtanReduced = q11EdgeS001G014082P08AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G014082P08AtanReduced q11EdgeS001G014082P08AtanRatio q11EdgeS001G014082P08AtanIndex q11EdgeS001G014082P08AtanSeries q11EdgeS001G014082P08AtanShifted
    q11EdgeS001G014082P08AtanIndex_exact q11EdgeS001G014082P08AtanRatio_exact q11EdgeS001G014082P08AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G014082P08AtanSeries.lo = N3.frac (1422640694554833150666964718157680347228999373475304263088101688644792518510363308800386770019387801743828866037452289209076636990244786577713104205462981646303) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8f7a14ab82dc40c3
  have hBridge5 : q11EdgeS001G014082P08AtanSeries.hi = N3.frac (1422640694570480956835977714895696410517609526137785824328236252345838927817148715540089528169096512444702256159678538429821362353679830234602911156968058972193) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_451f0e255007e09e
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (1422640694554833150666964718157680347228999373475304263088101688644792518510363308800386770019387801743828866037452289209076636990244786577713104205462981646303 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1422640694554833150666964718157680347228999373475304263088101688644792518510363308800386770019387801743828866037452289209076636990244786577713104205462981646303 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G014082P08AtanSeries.lo) = N3.frac (1422640694554833150666964718157680347228999373475304263088101688644792518510363308800386770019387801743828866037452289209076636990244786577713104205462981646303) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (1422640694570480956835977714895696410517609526137785824328236252345838927817148715540089528169096512444702256159678538429821362353679830234602911156968058972193 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1422640694570480956835977714895696410517609526137785824328236252345838927817148715540089528169096512444702256159678538429821362353679830234602911156968058972193 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G014082P08AtanSeries.hi) = N3.frac (1422640694570480956835977714895696410517609526137785824328236252345838927817148715540089528169096512444702256159678538429821362353679830234602911156968058972193) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G014082P08AtanShifted.lo = N3.frac (1422640694554833150666964718157680347228999373475304263088101688644792518510363308800386770019387801743828866037452289209076636990244786577713104205462981646303) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7706b5a2f06ed0d3
  have hBridge17 : q11EdgeS001G014082P08AtanShifted.hi = N3.frac (1422640694570480956835977714895696410517609526137785824328236252345838927817148715540089528169096512444702256159678538429821362353679830234602911156968058972193) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_569041a7a96182e2
  have hInt18 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (1422640694554833150666964718157680347228999373475304263088101688644792518510363308800386770019387801743828866037452289209076636990244786577713104205462981646303 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1422640694554833150666964718157680347228999373475304263088101688644792518510363308800386770019387801743828866037452289209076636990244786577713104205462981646303 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G014082P08AtanSeries.lo) = q11EdgeS001G014082P08AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (1422640694570480956835977714895696410517609526137785824328236252345838927817148715540089528169096512444702256159678538429821362353679830234602911156968058972193 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1422640694570480956835977714895696410517609526137785824328236252345838927817148715540089528169096512444702256159678538429821362353679830234602911156968058972193 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G014082P08AtanSeries.hi) = q11EdgeS001G014082P08AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G014082P08AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_c341f7fb0ee6b45e : q11EdgeS001G014082P08AtanPositive.lo = N3.frac (487562459461397831549982613638273054396468022002696494642222226754544812732928464171084107608014641195345170952559876372813357961688406085172369740061800015666222957887749923) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G014082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_528f11c41deeb5d7 : q11EdgeS001G014082P08AtanPositive.hi = N3.frac (487562459461696289768650765063833058007981563918799619143855267619376537247733945715059210361310003325568577126761893190667250201444436127688683213312218332156297736043888861) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G014082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G014082P08AtanPositive_exact : atanP q11EdgeS001G014082P08AtanMagnitude = q11EdgeS001G014082P08AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G014082P08AtanMagnitude q11EdgeS001G014082P08AtanReduced q11EdgeS001G014082P08AtanShifted q11EdgeS001G014082P08AtanPositive
    q11EdgeS001G014082P08AtanReduced_exact q11EdgeS001G014082P08AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G014082P08AtanMagnitude = N3.frac (14424381842945311711) (1197250357500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1197250357500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1197250357499999999 rfl
  have hInt7 : (1 : Int) * 1197250357500000000 < (14424381842945311711 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13227131485445311710 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G014082P08AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G014082P08AtanShifted.lo = N3.frac (1422640694554833150666964718157680347228999373475304263088101688644792518510363308800386770019387801743828866037452289209076636990244786577713104205462981646303) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7706b5a2f06ed0d3
  have hBridge24 : q11EdgeS001G014082P08AtanShifted.hi = N3.frac (1422640694570480956835977714895696410517609526137785824328236252345838927817148715540089528169096512444702256159678538429821362353679830234602911156968058972193) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_569041a7a96182e2
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (1422640694570480956835977714895696410517609526137785824328236252345838927817148715540089528169096512444702256159678538429821362353679830234602911156968058972193 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (487562459461397831549982613638273054396468022002696494642222226754544812732928464171084107608014641195345170952559876372813357961688406085172369740061800015666222957887749923 : Int) * 100000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G014082P08AtanShifted.hi) = N3.frac (487562459461397831549982613638273054396468022002696494642222226754544812732928464171084107608014641195345170952559876372813357961688406085172369740061800015666222957887749923) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (1422640694554833150666964718157680347228999373475304263088101688644792518510363308800386770019387801743828866037452289209076636990244786577713104205462981646303 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (487562459461696289768650765063833058007981563918799619143855267619376537247733945715059210361310003325568577126761893190667250201444436127688683213312218332156297736043888861 : Int) * 200000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G014082P08AtanShifted.lo) = N3.frac (487562459461696289768650765063833058007981563918799619143855267619376537247733945715059210361310003325568577126761893190667250201444436127688683213312218332156297736043888861) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G014082P08AtanPositive.lo = N3.frac (487562459461397831549982613638273054396468022002696494642222226754544812732928464171084107608014641195345170952559876372813357961688406085172369740061800015666222957887749923) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c341f7fb0ee6b45e
  have hBridge46 : q11EdgeS001G014082P08AtanPositive.hi = N3.frac (487562459461696289768650765063833058007981563918799619143855267619376537247733945715059210361310003325568577126761893190667250201444436127688683213312218332156297736043888861) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_528f11c41deeb5d7
  have hInt47 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (487562459461397831549982613638273054396468022002696494642222226754544812732928464171084107608014641195345170952559876372813357961688406085172369740061800015666222957887749923 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (487562459461397831549982613638273054396468022002696494642222226754544812732928464171084107608014641195345170952559876372813357961688406085172369740061800015666222957887749923 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G014082P08AtanShifted.hi) = q11EdgeS001G014082P08AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (487562459461696289768650765063833058007981563918799619143855267619376537247733945715059210361310003325568577126761893190667250201444436127688683213312218332156297736043888861 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (487562459461696289768650765063833058007981563918799619143855267619376537247733945715059210361310003325568577126761893190667250201444436127688683213312218332156297736043888861 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G014082P08AtanShifted.lo) = q11EdgeS001G014082P08AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G014082P08AtanValue_exact : atanI q11EdgeS001G014082P08AtanArgument = q11EdgeS001G014082P08AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G014082P08AtanArgument q11EdgeS001G014082P08AtanMagnitude q11EdgeS001G014082P08AtanPositive q11EdgeS001G014082P08AtanValue
    q11EdgeS001G014082P08AtanMagnitude_exact q11EdgeS001G014082P08AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G014082P08AtanArgument = N3.frac (14424381842945311711) (1197250357500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1197250357500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1197250357499999999 rfl
  have hInt7 : (0 : Int) * 1197250357500000000 ≤ (14424381842945311711 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14424381842945311711 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G014082P08AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G014082P08AtanPositive.lo = N3.frac (487562459461397831549982613638273054396468022002696494642222226754544812732928464171084107608014641195345170952559876372813357961688406085172369740061800015666222957887749923) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c341f7fb0ee6b45e
  have hBridge10 : q11EdgeS001G014082P08AtanPositive.hi = N3.frac (487562459461696289768650765063833058007981563918799619143855267619376537247733945715059210361310003325568577126761893190667250201444436127688683213312218332156297736043888861) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_528f11c41deeb5d7
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1636056042638 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) ≤ (487562459461397831549982613638273054396468022002696494642222226754544812732928464171084107608014641195345170952559876372813357961688406085172369740061800015666222957887749923 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 179343825362219386755282816416218670744788048011092402119335361830002424984019477842237087146948307830865822444516062891899052220919511621927102839180916728901416527748661248 rfl
  have hInt13 : (487562459461397831549982613638273054396468022002696494642222226754544812732928464171084107608014641195345170952559876372813357961688406085172369740061800015666222957887749923 : Int) * 1099511627776 < ((1636056042638 : Int)+1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 148322574488184414433037472236224004392097820797818383307942104116420568036088445101578249094874698299937934636652700216123595159323616222711082772515620871098583472251338751 rfl
  have hBridge14 : (rdn q11EdgeS001G014082P08AtanPositive.lo) = N3.frac (1636056042638) 1099511627776 := root129_rdn_cert (1636056042638 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1636056042640 : Int)-1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) < (487562459461696289768650765063833058007981563918799619143855267619376537247733945715059210361310003325568577126761893190667250201444436127688683213312218332156297736043888861 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 179835707342760110253296991019469202849654626672315148207914109482558256387502508791064714818449510832130194624008055255323457999346697785536594064412041407319828135344603135 rfl
  have hInt17 : (487562459461696289768650765063833058007981563918799619143855267619376537247733945715059210361310003325568577126761893190667250201444436127688683213312218332156297736043888861 : Int) * 1099511627776 ≤ (1636056042640 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 147830692507643690935023297632973472287231242136595637219363356463864736632605414152750621423373495298673562457160707852699189380896430059101591547284496192680171864655396864 rfl
  have hBridge18 : (rup q11EdgeS001G014082P08AtanPositive.hi) = N3.frac (1636056042640) 1099511627776 := root129_rup_cert (1636056042640 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G014082P08AtanValue.lo = N3.frac (818028021319) (549755813888) := rfl
  have hBridge20 : q11EdgeS001G014082P08AtanValue.hi = N3.frac (102253502665) (68719476736) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1636056042638 : Int) * 549755813888 = (818028021319 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G014082P08AtanPositive.lo) = q11EdgeS001G014082P08AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1636056042640 : Int) * 68719476736 = (102253502665 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G014082P08AtanPositive.hi) = q11EdgeS001G014082P08AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G014082P08 : EV := ⟨⟨((-926643039527 : Rat) / 1099511627776), ((-926643037499 : Rat) / 1099511627776)⟩, ⟨((159293203429 : Rat) / 1099511627776), ((318586410377 : Rat) / 2199023255552)⟩, ⟨((818028021319 : Rat) / 549755813888), ((102253502665 : Rat) / 68719476736)⟩⟩
theorem q11EdgeS001G014082P08AtU_exact : edge q11EdgeS001G014082P08U q11EdgeS001G014082Y = q11EdgeS001G014082P08 := by
  refine q11Edge082_exact q11EdgeS001G014082P08U q11EdgeS001G014082Y q11EdgeS001G014082P08LogArgument q11EdgeS001G014082P08AtanArgument q11EdgeS001G014082P08LogValue q11EdgeS001G014082P08AtanValue q11EdgeS001G014082P08
    q11EdgeS001G014082P08LogArgument_exact q11EdgeS001G014082P08AtanArgument_exact q11EdgeS001G014082P08LogValue_exact q11EdgeS001G014082P08AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G014082P08U = N3.frac (14424381842945311711) (12521866988326445000) := rfl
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
  have hInt18 : (0 : Int) * 12521866988326445000 ≤ (14424381842945311711 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14424381842945311711 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G014082P08U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (2504373397665289 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2504373397665288 rfl
  have hInt22 : (0 : Int) * 2504373397665289 ≤ (239450071500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 239450071500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G014082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G014082P08LogValue.lo = N3.frac (159293203429) (549755813888) := rfl
  have hBridge25 : q11EdgeS001G014082P08LogValue.hi = N3.frac (318586410377) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (159293203429 : Int) * (1099511627776 : Int) = (159293203429 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G014082P08LogValue.lo) = N3.frac (159293203429) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (318586410377 : Int) * (2199023255552 : Int) = (318586410377 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G014082P08LogValue.hi) = N3.frac (318586410377) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G014082P08AtanValue.lo = N3.frac (818028021319) (549755813888) := rfl
  have hBridge37 : q11EdgeS001G014082P08AtanValue.hi = N3.frac (102253502665) (68719476736) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((159293203429 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-940218424347 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G014082P08LogValue.lo) - (1 : Rat)) = N3.frac (-940218424347) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (12521866988326445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (13767938355129368332017336320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (14424381842945311711 : Int) * (-940218424347 : Int) * (13767938355129368332017336320000 : Int) = (-13562069568553516994607186627717 : Int) * 12521866988326445000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS001G014082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G014082P08LogValue.lo) - (1 : Rat))) = N3.frac (-13562069568553516994607186627717) (13767938355129368332017336320000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (2504373397665289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (43024807359779276037554176 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (239450071500000 : Int) * (818028021319 : Int) * (43024807359779276037554176 : Int) = (6121152131057439822140625 : Int) * 2504373397665289 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS001G014082Y * q11EdgeS001G014082P08AtanValue.lo) = N3.frac (6121152131057439822140625) (43024807359779276037554176) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (13767938355129368332017336320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (43024807359779276037554176 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (13767938355129368332017336320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-13562069568553516994607186627717 : Int) * 43024807359779276037554176 + (6121152131057439822140625 : Int) * 13767938355129368332017336320000) * (13767938355129368332017336320000 : Int) = (-11603300886615136251522186627717 : Int) * 13767938355129368332017336320000 * 43024807359779276037554176 := rfl
  have hBridge57 : ((q11EdgeS001G014082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G014082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS001G014082Y * q11EdgeS001G014082P08AtanValue.lo)) = N3.frac (-11603300886615136251522186627717) (13767938355129368332017336320000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((318586410377 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1880436845175 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G014082P08LogValue.hi) - (1 : Rat)) = N3.frac (-1880436845175) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (12521866988326445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (1101435068410349466561386905600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (14424381842945311711 : Int) * (-1880436845175 : Int) * (1101435068410349466561386905600 : Int) = (-1084965563453905371355592853777 : Int) * 12521866988326445000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS001G014082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G014082P08LogValue.hi) - (1 : Rat))) = N3.frac (-1084965563453905371355592853777) (1101435068410349466561386905600) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (2504373397665289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (5378100919972409504694272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (239450071500000 : Int) * (102253502665 : Int) * (5378100919972409504694272 : Int) = (765144016383115329609375 : Int) * 2504373397665289 * 68719476736 := rfl
  have hBridge72 : (q11EdgeS001G014082Y * q11EdgeS001G014082P08AtanValue.hi) = N3.frac (765144016383115329609375) (5378100919972409504694272) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1101435068410349466561386905600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (5378100919972409504694272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1101435068410349466561386905600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-1084965563453905371355592853777 : Int) * 5378100919972409504694272 + (765144016383115329609375 : Int) * 1101435068410349466561386905600) * (1101435068410349466561386905600 : Int) = (-928264068898643351851592853777 : Int) * 1101435068410349466561386905600 * 5378100919972409504694272 := rfl
  have hBridge77 : ((q11EdgeS001G014082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G014082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS001G014082Y * q11EdgeS001G014082P08AtanValue.hi)) = N3.frac (-928264068898643351851592853777) (1101435068410349466561386905600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (13767938355129368332017336320000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-926643039527 : Int) * 13767938355129368332017336320000 ≤ (-11603300886615136251522186627717 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 530151732896262403033931972608 rfl
  have hInt80 : (-11603300886615136251522186627717 : Int) * 1099511627776 < ((-926643039527 : Int)+1) * 13767938355129368332017336320000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13237786622233105928983404347391 rfl
  have hBridge81 : (rdn ((q11EdgeS001G014082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G014082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS001G014082Y * q11EdgeS001G014082P08AtanValue.lo))) = N3.frac (-926643039527) 1099511627776 := root129_rdn_cert (-926643039527 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1101435068410349466561386905600 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-926643037499 : Int)-1) * 1101435068410349466561386905600 < (-928264068898643351851592853777 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 66158778522680183151340290047 rfl
  have hInt84 : (-928264068898643351851592853777 : Int) * 1099511627776 ≤ (-926643037499 : Int) * 1101435068410349466561386905600 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1035276289887669283410046615552 rfl
  have hBridge85 : (rup ((q11EdgeS001G014082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G014082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS001G014082Y * q11EdgeS001G014082P08AtanValue.hi))) = N3.frac (-926643037499) 1099511627776 := root129_rup_cert (-926643037499 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G014082P08.g.lo = N3.frac (-926643039527) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-926643039527 : Int) * 1099511627776 = (-926643039527 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G014082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G014082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS001G014082Y * q11EdgeS001G014082P08AtanValue.lo))) = q11EdgeS001G014082P08.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G014082P08.g.hi = N3.frac (-926643037499) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-926643037499 : Int) * 1099511627776 = (-926643037499 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G014082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G014082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS001G014082Y * q11EdgeS001G014082P08AtanValue.hi))) = q11EdgeS001G014082P08.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G014082P08.l.lo = N3.frac (159293203429) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (159293203429 : Int) * 1099511627776 = (159293203429 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G014082P08LogValue.lo) = q11EdgeS001G014082P08.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G014082P08.l.hi = N3.frac (318586410377) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (318586410377 : Int) * 2199023255552 = (318586410377 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G014082P08LogValue.hi) = q11EdgeS001G014082P08.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G014082P08.a.lo = N3.frac (818028021319) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (818028021319 : Int) * 549755813888 = (818028021319 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS001G014082P08AtanValue.lo = q11EdgeS001G014082P08.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G014082P08.a.hi = N3.frac (102253502665) (68719476736) := rfl
  have hInt112 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (102253502665 : Int) * 68719476736 = (102253502665 : Int) * 68719476736 := rfl
  have hBridge115 : q11EdgeS001G014082P08AtanValue.hi = q11EdgeS001G014082P08.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G014082P08_exact : edge (q11EdgeS001G014082X - pinnedEdge 8) q11EdgeS001G014082Y = q11EdgeS001G014082P08 := by
  rw [q11EdgeS001G014082P08U_exact]
  exact q11EdgeS001G014082P08AtU_exact

end Li2Lean.P0.Q11Data
end
