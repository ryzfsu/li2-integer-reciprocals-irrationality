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
def q11EdgeS001G014082F04U : Rat := ((86425117025822370461 : Rat) / 12521866988326445000)
def q11EdgeS001G014082F04LogArgument : Rat := ((7470734261345625655091582690225125352521 : Rat) / 156797152873339593881901886338025000000)
def q11EdgeS001G014082F04AtanArgument : Rat := ((86425117025822370461 : Rat) / 1197250357500000000)
theorem q11EdgeS001G014082F04U_exact : q11EdgeS001G014082X + frequencyEdge 4 = q11EdgeS001G014082F04U := by
  have hBridge1 : q11EdgeS001G014082X = N3.frac (30076715578353367961) (12521866988326445000) := rfl
  have hBridge2 : frequencyEdge 4 = N3.frac (9) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (12521866988326445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12521866988326445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((30076715578353367961 : Int) * 2 + (9 : Int) * 12521866988326445000) * (12521866988326445000 : Int) = (86425117025822370461 : Int) * 12521866988326445000 * 2 := rfl
  have hBridge7 : (q11EdgeS001G014082X + frequencyEdge 4) = N3.frac (86425117025822370461) (12521866988326445000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G014082F04U = N3.frac (86425117025822370461) (12521866988326445000) := rfl
  have hInt9 : (12521866988326445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (12521866988326445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (86425117025822370461 : Int) * 12521866988326445000 = (86425117025822370461 : Int) * 12521866988326445000 := rfl
  have hBridge12 : (q11EdgeS001G014082X + frequencyEdge 4) = q11EdgeS001G014082F04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G014082F04LogArgument_exact : q11EdgeS001G014082F04U ^ 2 + q11EdgeS001G014082Y ^ 2 = q11EdgeS001G014082F04LogArgument := by
  have hBridge1 : q11EdgeS001G014082F04U = N3.frac (86425117025822370461) (12521866988326445000) := rfl
  have hInt2 : (12521866988326445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (12521866988326445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (156797152873339593881901886338025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (86425117025822370461 : Int) * (86425117025822370461 : Int) * (156797152873339593881901886338025000000 : Int) = (7469300852927091777285332690225125352521 : Int) * 12521866988326445000 * 12521866988326445000 := rfl
  have hBridge6 : (q11EdgeS001G014082F04U * q11EdgeS001G014082F04U) = N3.frac (7469300852927091777285332690225125352521) (156797152873339593881901886338025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G014082F04U ^ 2) = (q11EdgeS001G014082F04U * q11EdgeS001G014082F04U) := pow_two q11EdgeS001G014082F04U
  have hBridge8 : (q11EdgeS001G014082F04U ^ 2) = N3.frac (7469300852927091777285332690225125352521) (156797152873339593881901886338025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((7469300852927091777285332690225125352521 : Int) * 6271886114933583755276075453521 + (57336336741355112250000000000 : Int) * 156797152873339593881901886338025000000) * (156797152873339593881901886338025000000 : Int) = (7470734261345625655091582690225125352521 : Int) * 156797152873339593881901886338025000000 * 6271886114933583755276075453521 := rfl
  have hBridge21 : ((q11EdgeS001G014082F04U ^ 2) + (q11EdgeS001G014082Y ^ 2)) = N3.frac (7470734261345625655091582690225125352521) (156797152873339593881901886338025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G014082F04LogArgument = N3.frac (7470734261345625655091582690225125352521) (156797152873339593881901886338025000000) := rfl
  have hInt23 : (156797152873339593881901886338025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (156797152873339593881901886338025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7470734261345625655091582690225125352521 : Int) * 156797152873339593881901886338025000000 = (7470734261345625655091582690225125352521 : Int) * 156797152873339593881901886338025000000 := rfl
  have hBridge26 : ((q11EdgeS001G014082F04U ^ 2) + (q11EdgeS001G014082Y ^ 2)) = q11EdgeS001G014082F04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G014082F04AtanArgument_exact : q11EdgeS001G014082F04U / q11EdgeS001G014082Y = q11EdgeS001G014082F04AtanArgument := by
  have hBridge1 : q11EdgeS001G014082F04U = N3.frac (86425117025822370461) (12521866988326445000) := rfl
  have hBridge2 : q11EdgeS001G014082Y = N3.frac (239450071500000) (2504373397665289) := rfl
  have hInt3 : (12521866988326445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2504373397665289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1197250357500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (239450071500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (86425117025822370461 : Int) * 2504373397665289 * (1197250357500000000 : Int) = (86425117025822370461 : Int) * 12521866988326445000 * (239450071500000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G014082F04U / q11EdgeS001G014082Y) = N3.frac (86425117025822370461) (1197250357500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G014082F04AtanArgument = N3.frac (86425117025822370461) (1197250357500000000) := rfl
  have hInt10 : (1197250357500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1197250357500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (86425117025822370461 : Int) * 1197250357500000000 = (86425117025822370461 : Int) * 1197250357500000000 := rfl
  have hBridge13 : (q11EdgeS001G014082F04U / q11EdgeS001G014082Y) = q11EdgeS001G014082F04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G014082F04LogK : Int := 6
def q11EdgeS001G014082F04LogDown : Rat := ((204637384937 : Rat) / 274877906944)
def q11EdgeS001G014082F04LogUp : Rat := ((818549539749 : Rat) / 1099511627776)
def q11EdgeS001G014082F04LogY : Rat := ((-70240522007 : Rat) / 479515291881)
theorem q11EdgeS001G014082F04LogK_exact : logRed q11EdgeS001G014082F04LogArgument = q11EdgeS001G014082F04LogK := by
  have hBridge1 : q11EdgeS001G014082F04LogArgument = N3.frac (7470734261345625655091582690225125352521) (156797152873339593881901886338025000000) := rfl
  have hInt2 : (156797152873339593881901886338025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (71341527923334028511416107894282949881 : Int) * 7470734261345625655091582690225125352521 + (-3399128027178733958524055568605457439676 : Int) * 156797152873339593881901886338025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G014082F04LogArgument.num = (7470734261345625655091582690225125352521 : Int) ∧ q11EdgeS001G014082F04LogArgument.den = (156797152873339593881901886338025000000 : Nat) := N3.canonical hInt2 (71341527923334028511416107894282949881) (-3399128027178733958524055568605457439676) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 132 ≤ 7470734261345625655091582690225125352521 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (7470734261345625655091582690225125352521 : Nat) < 2 ^ (132 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 7470734261345625655091582690225125352521 = 132 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 126 ≤ 156797152873339593881901886338025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (156797152873339593881901886338025000000 : Nat) < 2 ^ (126 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 156797152873339593881901886338025000000 = 126 := N3.log2 hInt8 hInt9
  have hBridge11 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt12 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt13 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge14 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (6 : Int) = (64 : Rat) := hBridge14
  have hBridge16 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge15.trans hBridge11
  have hInt17 : (156797152873339593881901886338025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (10035017783893734008441720725633600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7470734261345625655091582690225125352521 : Int) * 1 * (10035017783893734008441720725633600000000 : Int) = (7470734261345625655091582690225125352521 : Int) * 156797152873339593881901886338025000000 * (64 : Int) := rfl
  have hBridge22 : (q11EdgeS001G014082F04LogArgument / pow2z (6 : Int)) = N3.frac (7470734261345625655091582690225125352521) (10035017783893734008441720725633600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (10035017783893734008441720725633600000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10035017783893734008441720725633599999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (7470734261345625655091582690225125352521 : Int) * 3 ≤ (4 : Int) * 10035017783893734008441720725633600000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17727868351538059068492134831859023942437 rfl
  have hBridge42 : (q11EdgeS001G014082F04LogArgument / pow2z (6 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (10035017783893734008441720725633600000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10035017783893734008441720725633599999999 rfl
  have hInt45 : (2 : Int) * 10035017783893734008441720725633600000000 ≤ (7470734261345625655091582690225125352521 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2342167216249408948391306619408176057563 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G014082F04LogArgument / pow2z (6 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (132 : Int) - 126 = 6 := rfl
  have he : (Nat.log2 q11EdgeS001G014082F04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G014082F04LogArgument.den : Int) = 6 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 7470734261345625655091582690225125352521 : Int) - (Nat.log2 156797152873339593881901886338025000000 : Int)) = 6
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G014082F04LogArgument (6) he hBridge42 hBridge46
theorem q11EdgeS001G014082F04LogDown_exact : rdn (q11EdgeS001G014082F04LogArgument / pow2z q11EdgeS001G014082F04LogK) = q11EdgeS001G014082F04LogDown := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G014082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS001G014082F04LogK]
  have hBridge8 : pow2z q11EdgeS001G014082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G014082F04LogArgument = N3.frac (7470734261345625655091582690225125352521) (156797152873339593881901886338025000000) := rfl
  have hInt10 : (156797152873339593881901886338025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (10035017783893734008441720725633600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7470734261345625655091582690225125352521 : Int) * 1 * (10035017783893734008441720725633600000000 : Int) = (7470734261345625655091582690225125352521 : Int) * 156797152873339593881901886338025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS001G014082F04LogArgument / pow2z q11EdgeS001G014082F04LogK) = N3.frac (7470734261345625655091582690225125352521) (10035017783893734008441720725633600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (10035017783893734008441720725633600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (818549539748 : Int) * 10035017783893734008441720725633600000000 ≤ (7470734261345625655091582690225125352521 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4850960215786779436996874559677735223296 rfl
  have hInt18 : (7470734261345625655091582690225125352521 : Int) * 1099511627776 < ((818549539748 : Int)+1) * 10035017783893734008441720725633600000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5184057568106954571444846165955864776703 rfl
  have hBridge19 : (rdn (q11EdgeS001G014082F04LogArgument / pow2z q11EdgeS001G014082F04LogK)) = N3.frac (818549539748) 1099511627776 := root129_rdn_cert (818549539748 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G014082F04LogDown = N3.frac (204637384937) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (818549539748 : Int) * 274877906944 = (204637384937 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G014082F04LogArgument / pow2z q11EdgeS001G014082F04LogK)) = q11EdgeS001G014082F04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G014082F04LogUp_exact : rup (q11EdgeS001G014082F04LogArgument / pow2z q11EdgeS001G014082F04LogK) = q11EdgeS001G014082F04LogUp := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G014082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS001G014082F04LogK]
  have hBridge8 : pow2z q11EdgeS001G014082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G014082F04LogArgument = N3.frac (7470734261345625655091582690225125352521) (156797152873339593881901886338025000000) := rfl
  have hInt10 : (156797152873339593881901886338025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (10035017783893734008441720725633600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7470734261345625655091582690225125352521 : Int) * 1 * (10035017783893734008441720725633600000000 : Int) = (7470734261345625655091582690225125352521 : Int) * 156797152873339593881901886338025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS001G014082F04LogArgument / pow2z q11EdgeS001G014082F04LogK) = N3.frac (7470734261345625655091582690225125352521) (10035017783893734008441720725633600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (10035017783893734008441720725633600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((818549539749 : Int)-1) * 10035017783893734008441720725633600000000 < (7470734261345625655091582690225125352521 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4850960215786779436996874559677735223295 rfl
  have hInt18 : (7470734261345625655091582690225125352521 : Int) * 1099511627776 ≤ (818549539749 : Int) * 10035017783893734008441720725633600000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5184057568106954571444846165955864776704 rfl
  have hBridge19 : (rup (q11EdgeS001G014082F04LogArgument / pow2z q11EdgeS001G014082F04LogK)) = N3.frac (818549539749) 1099511627776 := root129_rup_cert (818549539749 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G014082F04LogUp = N3.frac (818549539749) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (818549539749 : Int) * 1099511627776 = (818549539749 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G014082F04LogArgument / pow2z q11EdgeS001G014082F04LogK)) = q11EdgeS001G014082F04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G014082F04LogY_exact : logCoordinate q11EdgeS001G014082F04LogDown = q11EdgeS001G014082F04LogY := by
  have hBridge1 : q11EdgeS001G014082F04LogDown = N3.frac (204637384937) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((204637384937 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-70240522007 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS001G014082F04LogDown - (1 : Rat)) = N3.frac (-70240522007) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((204637384937 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (479515291881 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS001G014082F04LogDown + (1 : Rat)) = N3.frac (479515291881) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (479515291881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (479515291881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-70240522007 : Int) * 274877906944 * (479515291881 : Int) = (-70240522007 : Int) * 274877906944 * (479515291881 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G014082F04LogDown - (1 : Rat)) / (q11EdgeS001G014082F04LogDown + (1 : Rat))) = N3.frac (-70240522007) (479515291881) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G014082F04LogDown = ((q11EdgeS001G014082F04LogDown - (1 : Rat)) / (q11EdgeS001G014082F04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G014082F04LogDown = N3.frac (-70240522007) (479515291881) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G014082F04LogY = N3.frac (-70240522007) (479515291881) := rfl
  have hInt23 : (479515291881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (479515291881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-70240522007 : Int) * 479515291881 = (-70240522007 : Int) * 479515291881 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G014082F04LogDown = q11EdgeS001G014082F04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G014082F04LogH0 : Rat := ((83080592932338146138212031028184526830844023978454923690331199090895829106436550866515379880428891750950364219965244484 : Rat) / 82482931909016316997729397027756210705811358910724233768913318920385546979950240154518604852974255465943418395741872795)
def q11EdgeS001G014082F04LogH1 : Rat := ((121137741717475665769810008049603849673573645416586440339144795903973091144244876168469947534361 : Rat) / 358722953649842775098228559165092628336369656559257496043662925292301541080116732500663800047595)
def q11EdgeS001G014082F04LogH2 : Rat := ((316884697564835633323306596457857896469144317947746087620006629094748704 : Rat) / 1560106491088501587154775193478945036573648225049474192237503507473934395)
def q11EdgeS001G014082F04LogH3 : Rat := ((197148949318375171499280361098955366566619681885 : Rat) / 1356998340235730076666369123193748058517749762639)
def q11EdgeS001G014082F04LogH4 : Rat := ((95321764630047019684156 : Rat) / 843094688874975623233257)
def q11EdgeS001G014082F04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G014082F04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G014082F04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G014082F04LogP1 : Rat := ((4933730931815851308049 : Rat) / 229934915147720624518161)
def q11EdgeS001G014082F04LogP2 : Rat := ((24341700907556508428901934484083264292186401 : Rat) / 52870065203989483506481913890665508773418821921)
def q11EdgeS001G014082F04LogP3 : Rat := ((120095402700621525791603196359960065383393699374679380385979641649 : Rat) / 12156673956533778601206040468667104181093362792593305394058468889407281)
def q11EdgeS001G014082F04LogP4 : Rat := ((592518403072937346106420428921967242437874683147816331535799722577857470358620929332801 : Rat) / 2795243794674099546219962798689033467556127193968240228911659158121830190234675837667510130241)
def q11EdgeS001G014082F04LogP5 : Rat := ((2923326372911083347700459442836142513477640775841475443870813196005081309954180076989172616887644688691015249 : Rat) / 642724144745581690891397898917580862642685913590058964433090796782225041402209663541703414438760432202156506979806801)
def q11EdgeS001G014082F04LogP6 : Rat := ((14422905749824452070462430585222784396144861284670036788987192372801351117825012246562162512103697557430765102319279007490455439201 : Rat) / 147784721685466634775388084305760316051744257214096022391241121639991710224630795374474929709406992558023003009513581171375948856327495812961)
theorem q11EdgeS001G014082F04LogH6_exact : hsum (q11EdgeS001G014082F04LogY ^ 2) 6 0 = q11EdgeS001G014082F04LogH6 := by
  have hBridge1 : q11EdgeS001G014082F04LogY = N3.frac (-70240522007) (479515291881) := rfl
  have hInt2 : (479515291881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (479515291881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (229934915147720624518161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-70240522007 : Int) * (-70240522007 : Int) * (229934915147720624518161 : Int) = (4933730931815851308049 : Int) * 479515291881 * 479515291881 := rfl
  have hBridge6 : (q11EdgeS001G014082F04LogY * q11EdgeS001G014082F04LogY) = N3.frac (4933730931815851308049) (229934915147720624518161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G014082F04LogY ^ 2) = (q11EdgeS001G014082F04LogY * q11EdgeS001G014082F04LogY) := pow_two q11EdgeS001G014082F04LogY
  have hBridge8 : (q11EdgeS001G014082F04LogY ^ 2) = N3.frac (4933730931815851308049) (229934915147720624518161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G014082F04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G014082F04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G014082F04LogH5_exact : hsum (q11EdgeS001G014082F04LogY ^ 2) 5 1 = q11EdgeS001G014082F04LogH5 := by
  have hBridge1 : q11EdgeS001G014082F04LogY = N3.frac (-70240522007) (479515291881) := rfl
  have hInt2 : (479515291881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (479515291881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (229934915147720624518161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-70240522007 : Int) * (-70240522007 : Int) * (229934915147720624518161 : Int) = (4933730931815851308049 : Int) * 479515291881 * 479515291881 := rfl
  have hBridge6 : (q11EdgeS001G014082F04LogY * q11EdgeS001G014082F04LogY) = N3.frac (4933730931815851308049) (229934915147720624518161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G014082F04LogY ^ 2) = (q11EdgeS001G014082F04LogY * q11EdgeS001G014082F04LogY) := pow_two q11EdgeS001G014082F04LogY
  have hBridge8 : (q11EdgeS001G014082F04LogY ^ 2) = N3.frac (4933730931815851308049) (229934915147720624518161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G014082F04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G014082F04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (229934915147720624518161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4933730931815851308049 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 229934915147720624518161 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G014082F04LogY ^ 2) * q11EdgeS001G014082F04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G014082F04LogY ^ 2) * q11EdgeS001G014082F04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G014082F04LogY ^ 2) * q11EdgeS001G014082F04LogH6)) = q11EdgeS001G014082F04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G014082F04LogY ^ 2) 5 0 q11EdgeS001G014082F04LogH6 q11EdgeS001G014082F04LogH5 q11EdgeS001G014082F04LogH6_exact hBridge32
theorem q11EdgeS001G014082F04LogH4_exact : hsum (q11EdgeS001G014082F04LogY ^ 2) 4 2 = q11EdgeS001G014082F04LogH4 := by
  have hBridge1 : q11EdgeS001G014082F04LogY = N3.frac (-70240522007) (479515291881) := rfl
  have hInt2 : (479515291881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (479515291881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (229934915147720624518161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-70240522007 : Int) * (-70240522007 : Int) * (229934915147720624518161 : Int) = (4933730931815851308049 : Int) * 479515291881 * 479515291881 := rfl
  have hBridge6 : (q11EdgeS001G014082F04LogY * q11EdgeS001G014082F04LogY) = N3.frac (4933730931815851308049) (229934915147720624518161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G014082F04LogY ^ 2) = (q11EdgeS001G014082F04LogY * q11EdgeS001G014082F04LogY) := pow_two q11EdgeS001G014082F04LogY
  have hBridge8 : (q11EdgeS001G014082F04LogY ^ 2) = N3.frac (4933730931815851308049) (229934915147720624518161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G014082F04LogH4 = N3.frac (95321764630047019684156) (843094688874975623233257) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G014082F04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (229934915147720624518161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2529284066624926869699771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4933730931815851308049 : Int) * (1 : Int) * (2529284066624926869699771 : Int) = (4933730931815851308049 : Int) * 229934915147720624518161 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G014082F04LogY ^ 2) * q11EdgeS001G014082F04LogH5) = N3.frac (4933730931815851308049) (2529284066624926869699771) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2529284066624926869699771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (843094688874975623233257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2529284066624926869699771 + (4933730931815851308049 : Int) * 9) * (843094688874975623233257 : Int) = (95321764630047019684156 : Int) * 9 * 2529284066624926869699771 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G014082F04LogY ^ 2) * q11EdgeS001G014082F04LogH5)) = N3.frac (95321764630047019684156) (843094688874975623233257) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (843094688874975623233257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (843094688874975623233257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (95321764630047019684156 : Int) * 843094688874975623233257 = (95321764630047019684156 : Int) * 843094688874975623233257 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G014082F04LogY ^ 2) * q11EdgeS001G014082F04LogH5)) = q11EdgeS001G014082F04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G014082F04LogY ^ 2) 4 1 q11EdgeS001G014082F04LogH5 q11EdgeS001G014082F04LogH4 q11EdgeS001G014082F04LogH5_exact hBridge32
theorem q11EdgeS001G014082F04LogH3_exact : hsum (q11EdgeS001G014082F04LogY ^ 2) 3 3 = q11EdgeS001G014082F04LogH3 := by
  have hBridge1 : q11EdgeS001G014082F04LogY = N3.frac (-70240522007) (479515291881) := rfl
  have hInt2 : (479515291881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (479515291881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (229934915147720624518161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-70240522007 : Int) * (-70240522007 : Int) * (229934915147720624518161 : Int) = (4933730931815851308049 : Int) * 479515291881 * 479515291881 := rfl
  have hBridge6 : (q11EdgeS001G014082F04LogY * q11EdgeS001G014082F04LogY) = N3.frac (4933730931815851308049) (229934915147720624518161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G014082F04LogY ^ 2) = (q11EdgeS001G014082F04LogY * q11EdgeS001G014082F04LogY) := pow_two q11EdgeS001G014082F04LogY
  have hBridge8 : (q11EdgeS001G014082F04LogY ^ 2) = N3.frac (4933730931815851308049) (229934915147720624518161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G014082F04LogH3 = N3.frac (197148949318375171499280361098955366566619681885) (1356998340235730076666369123193748058517749762639) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G014082F04LogH4 = N3.frac (95321764630047019684156) (843094688874975623233257) := rfl
  have hInt19 : (229934915147720624518161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (843094688874975623233257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (193856905747961439523767017599106865502535680377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4933730931815851308049 : Int) * (95321764630047019684156 : Int) * (193856905747961439523767017599106865502535680377 : Int) = (470291938630533139359049071406928723440571644 : Int) * 229934915147720624518161 * 843094688874975623233257 := rfl
  have hBridge23 : ((q11EdgeS001G014082F04LogY ^ 2) * q11EdgeS001G014082F04LogH4) = N3.frac (470291938630533139359049071406928723440571644) (193856905747961439523767017599106865502535680377) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (193856905747961439523767017599106865502535680377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1356998340235730076666369123193748058517749762639 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 193856905747961439523767017599106865502535680377 + (470291938630533139359049071406928723440571644 : Int) * 7) * (1356998340235730076666369123193748058517749762639 : Int) = (197148949318375171499280361098955366566619681885 : Int) * 7 * 193856905747961439523767017599106865502535680377 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G014082F04LogY ^ 2) * q11EdgeS001G014082F04LogH4)) = N3.frac (197148949318375171499280361098955366566619681885) (1356998340235730076666369123193748058517749762639) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1356998340235730076666369123193748058517749762639 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1356998340235730076666369123193748058517749762639 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (197148949318375171499280361098955366566619681885 : Int) * 1356998340235730076666369123193748058517749762639 = (197148949318375171499280361098955366566619681885 : Int) * 1356998340235730076666369123193748058517749762639 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G014082F04LogY ^ 2) * q11EdgeS001G014082F04LogH4)) = q11EdgeS001G014082F04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G014082F04LogY ^ 2) 3 2 q11EdgeS001G014082F04LogH4 q11EdgeS001G014082F04LogH3 q11EdgeS001G014082F04LogH4_exact hBridge32
theorem q11EdgeS001G014082F04LogH2_exact : hsum (q11EdgeS001G014082F04LogY ^ 2) 2 4 = q11EdgeS001G014082F04LogH2 := by
  have hBridge1 : q11EdgeS001G014082F04LogY = N3.frac (-70240522007) (479515291881) := rfl
  have hInt2 : (479515291881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (479515291881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (229934915147720624518161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-70240522007 : Int) * (-70240522007 : Int) * (229934915147720624518161 : Int) = (4933730931815851308049 : Int) * 479515291881 * 479515291881 := rfl
  have hBridge6 : (q11EdgeS001G014082F04LogY * q11EdgeS001G014082F04LogY) = N3.frac (4933730931815851308049) (229934915147720624518161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G014082F04LogY ^ 2) = (q11EdgeS001G014082F04LogY * q11EdgeS001G014082F04LogY) := pow_two q11EdgeS001G014082F04LogY
  have hBridge8 : (q11EdgeS001G014082F04LogY ^ 2) = N3.frac (4933730931815851308049) (229934915147720624518161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G014082F04LogH2 = N3.frac (316884697564835633323306596457857896469144317947746087620006629094748704) (1560106491088501587154775193478945036573648225049474192237503507473934395) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G014082F04LogH3 = N3.frac (197148949318375171499280361098955366566619681885) (1356998340235730076666369123193748058517749762639) := rfl
  have hInt19 : (229934915147720624518161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1356998340235730076666369123193748058517749762639 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (312021298217700317430955038695789007314729645009894838447500701494786879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4933730931815851308049 : Int) * (197148949318375171499280361098955366566619681885 : Int) * (312021298217700317430955038695789007314729645009894838447500701494786879 : Int) = (972679869427063178470311552413777830882934587570249834501185519992365 : Int) * 229934915147720624518161 * 1356998340235730076666369123193748058517749762639 := rfl
  have hBridge23 : ((q11EdgeS001G014082F04LogY ^ 2) * q11EdgeS001G014082F04LogH3) = N3.frac (972679869427063178470311552413777830882934587570249834501185519992365) (312021298217700317430955038695789007314729645009894838447500701494786879) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (312021298217700317430955038695789007314729645009894838447500701494786879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1560106491088501587154775193478945036573648225049474192237503507473934395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 312021298217700317430955038695789007314729645009894838447500701494786879 + (972679869427063178470311552413777830882934587570249834501185519992365 : Int) * 5) * (1560106491088501587154775193478945036573648225049474192237503507473934395 : Int) = (316884697564835633323306596457857896469144317947746087620006629094748704 : Int) * 5 * 312021298217700317430955038695789007314729645009894838447500701494786879 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G014082F04LogY ^ 2) * q11EdgeS001G014082F04LogH3)) = N3.frac (316884697564835633323306596457857896469144317947746087620006629094748704) (1560106491088501587154775193478945036573648225049474192237503507473934395) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1560106491088501587154775193478945036573648225049474192237503507473934395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1560106491088501587154775193478945036573648225049474192237503507473934395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (316884697564835633323306596457857896469144317947746087620006629094748704 : Int) * 1560106491088501587154775193478945036573648225049474192237503507473934395 = (316884697564835633323306596457857896469144317947746087620006629094748704 : Int) * 1560106491088501587154775193478945036573648225049474192237503507473934395 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G014082F04LogY ^ 2) * q11EdgeS001G014082F04LogH3)) = q11EdgeS001G014082F04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G014082F04LogY ^ 2) 2 3 q11EdgeS001G014082F04LogH3 q11EdgeS001G014082F04LogH2 q11EdgeS001G014082F04LogH3_exact hBridge32
theorem q11EdgeS001G014082F04LogH1_exact : hsum (q11EdgeS001G014082F04LogY ^ 2) 1 5 = q11EdgeS001G014082F04LogH1 := by
  have hBridge1 : q11EdgeS001G014082F04LogY = N3.frac (-70240522007) (479515291881) := rfl
  have hInt2 : (479515291881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (479515291881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (229934915147720624518161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-70240522007 : Int) * (-70240522007 : Int) * (229934915147720624518161 : Int) = (4933730931815851308049 : Int) * 479515291881 * 479515291881 := rfl
  have hBridge6 : (q11EdgeS001G014082F04LogY * q11EdgeS001G014082F04LogY) = N3.frac (4933730931815851308049) (229934915147720624518161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G014082F04LogY ^ 2) = (q11EdgeS001G014082F04LogY * q11EdgeS001G014082F04LogY) := pow_two q11EdgeS001G014082F04LogY
  have hBridge8 : (q11EdgeS001G014082F04LogY ^ 2) = N3.frac (4933730931815851308049) (229934915147720624518161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G014082F04LogH1 = N3.frac (121137741717475665769810008049603849673573645416586440339144795903973091144244876168469947534361) (358722953649842775098228559165092628336369656559257496043662925292301541080116732500663800047595) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G014082F04LogH2 = N3.frac (316884697564835633323306596457857896469144317947746087620006629094748704) (1560106491088501587154775193478945036573648225049474192237503507473934395) := rfl
  have hInt19 : (229934915147720624518161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1560106491088501587154775193478945036573648225049474192237503507473934395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (358722953649842775098228559165092628336369656559257496043662925292301541080116732500663800047595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4933730931815851308049 : Int) * (316884697564835633323306596457857896469144317947746087620006629094748704 : Int) * (358722953649842775098228559165092628336369656559257496043662925292301541080116732500663800047595 : Int) = (1563423834194740737067154994572973561450426563500608324590487473205910784205965334915347518496 : Int) * 229934915147720624518161 * 1560106491088501587154775193478945036573648225049474192237503507473934395 := rfl
  have hBridge23 : ((q11EdgeS001G014082F04LogY ^ 2) * q11EdgeS001G014082F04LogH2) = N3.frac (1563423834194740737067154994572973561450426563500608324590487473205910784205965334915347518496) (358722953649842775098228559165092628336369656559257496043662925292301541080116732500663800047595) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (358722953649842775098228559165092628336369656559257496043662925292301541080116732500663800047595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (358722953649842775098228559165092628336369656559257496043662925292301541080116732500663800047595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 358722953649842775098228559165092628336369656559257496043662925292301541080116732500663800047595 + (1563423834194740737067154994572973561450426563500608324590487473205910784205965334915347518496 : Int) * 3) * (358722953649842775098228559165092628336369656559257496043662925292301541080116732500663800047595 : Int) = (121137741717475665769810008049603849673573645416586440339144795903973091144244876168469947534361 : Int) * 3 * 358722953649842775098228559165092628336369656559257496043662925292301541080116732500663800047595 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G014082F04LogY ^ 2) * q11EdgeS001G014082F04LogH2)) = N3.frac (121137741717475665769810008049603849673573645416586440339144795903973091144244876168469947534361) (358722953649842775098228559165092628336369656559257496043662925292301541080116732500663800047595) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (358722953649842775098228559165092628336369656559257496043662925292301541080116732500663800047595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (358722953649842775098228559165092628336369656559257496043662925292301541080116732500663800047595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (121137741717475665769810008049603849673573645416586440339144795903973091144244876168469947534361 : Int) * 358722953649842775098228559165092628336369656559257496043662925292301541080116732500663800047595 = (121137741717475665769810008049603849673573645416586440339144795903973091144244876168469947534361 : Int) * 358722953649842775098228559165092628336369656559257496043662925292301541080116732500663800047595 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G014082F04LogY ^ 2) * q11EdgeS001G014082F04LogH2)) = q11EdgeS001G014082F04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G014082F04LogY ^ 2) 1 4 q11EdgeS001G014082F04LogH2 q11EdgeS001G014082F04LogH1 q11EdgeS001G014082F04LogH2_exact hBridge32
theorem q11EdgeS001G014082F04LogH0_exact : hsum (q11EdgeS001G014082F04LogY ^ 2) 0 6 = q11EdgeS001G014082F04LogH0 := by
  have hBridge1 : q11EdgeS001G014082F04LogY = N3.frac (-70240522007) (479515291881) := rfl
  have hInt2 : (479515291881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (479515291881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (229934915147720624518161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-70240522007 : Int) * (-70240522007 : Int) * (229934915147720624518161 : Int) = (4933730931815851308049 : Int) * 479515291881 * 479515291881 := rfl
  have hBridge6 : (q11EdgeS001G014082F04LogY * q11EdgeS001G014082F04LogY) = N3.frac (4933730931815851308049) (229934915147720624518161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G014082F04LogY ^ 2) = (q11EdgeS001G014082F04LogY * q11EdgeS001G014082F04LogY) := pow_two q11EdgeS001G014082F04LogY
  have hBridge8 : (q11EdgeS001G014082F04LogY ^ 2) = N3.frac (4933730931815851308049) (229934915147720624518161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G014082F04LogH0 = N3.frac (83080592932338146138212031028184526830844023978454923690331199090895829106436550866515379880428891750950364219965244484) (82482931909016316997729397027756210705811358910724233768913318920385546979950240154518604852974255465943418395741872795) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G014082F04LogH1 = N3.frac (121137741717475665769810008049603849673573645416586440339144795903973091144244876168469947534361) (358722953649842775098228559165092628336369656559257496043662925292301541080116732500663800047595) := rfl
  have hInt19 : (229934915147720624518161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (358722953649842775098228559165092628336369656559257496043662925292301541080116732500663800047595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (82482931909016316997729397027756210705811358910724233768913318920385546979950240154518604852974255465943418395741872795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4933730931815851308049 : Int) * (121137741717475665769810008049603849673573645416586440339144795903973091144244876168469947534361 : Int) * (82482931909016316997729397027756210705811358910724233768913318920385546979950240154518604852974255465943418395741872795 : Int) = (597661023321829140482634000428316125032665067730689921417880170510282126486310711996775027454636285006945824223371689 : Int) * 229934915147720624518161 * 358722953649842775098228559165092628336369656559257496043662925292301541080116732500663800047595 := rfl
  have hBridge23 : ((q11EdgeS001G014082F04LogY ^ 2) * q11EdgeS001G014082F04LogH1) = N3.frac (597661023321829140482634000428316125032665067730689921417880170510282126486310711996775027454636285006945824223371689) (82482931909016316997729397027756210705811358910724233768913318920385546979950240154518604852974255465943418395741872795) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (82482931909016316997729397027756210705811358910724233768913318920385546979950240154518604852974255465943418395741872795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (82482931909016316997729397027756210705811358910724233768913318920385546979950240154518604852974255465943418395741872795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 82482931909016316997729397027756210705811358910724233768913318920385546979950240154518604852974255465943418395741872795 + (597661023321829140482634000428316125032665067730689921417880170510282126486310711996775027454636285006945824223371689 : Int) * 1) * (82482931909016316997729397027756210705811358910724233768913318920385546979950240154518604852974255465943418395741872795 : Int) = (83080592932338146138212031028184526830844023978454923690331199090895829106436550866515379880428891750950364219965244484 : Int) * 1 * 82482931909016316997729397027756210705811358910724233768913318920385546979950240154518604852974255465943418395741872795 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G014082F04LogY ^ 2) * q11EdgeS001G014082F04LogH1)) = N3.frac (83080592932338146138212031028184526830844023978454923690331199090895829106436550866515379880428891750950364219965244484) (82482931909016316997729397027756210705811358910724233768913318920385546979950240154518604852974255465943418395741872795) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (82482931909016316997729397027756210705811358910724233768913318920385546979950240154518604852974255465943418395741872795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (82482931909016316997729397027756210705811358910724233768913318920385546979950240154518604852974255465943418395741872795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (83080592932338146138212031028184526830844023978454923690331199090895829106436550866515379880428891750950364219965244484 : Int) * 82482931909016316997729397027756210705811358910724233768913318920385546979950240154518604852974255465943418395741872795 = (83080592932338146138212031028184526830844023978454923690331199090895829106436550866515379880428891750950364219965244484 : Int) * 82482931909016316997729397027756210705811358910724233768913318920385546979950240154518604852974255465943418395741872795 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G014082F04LogY ^ 2) * q11EdgeS001G014082F04LogH1)) = q11EdgeS001G014082F04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G014082F04LogY ^ 2) 0 5 q11EdgeS001G014082F04LogH1 q11EdgeS001G014082F04LogH0 q11EdgeS001G014082F04LogH1_exact hBridge32
theorem q11EdgeS001G014082F04LogP0_exact : (q11EdgeS001G014082F04LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G014082F04LogP0 := by
  have hBridge1 : q11EdgeS001G014082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G014082F04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G014082F04LogP1_exact : (q11EdgeS001G014082F04LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G014082F04LogP1 := by
  have hBridge1 : q11EdgeS001G014082F04LogP1 = N3.frac (4933730931815851308049) (229934915147720624518161) := rfl
  have hBridge2 : q11EdgeS001G014082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G014082F04LogY = N3.frac (-70240522007) (479515291881) := rfl
  have hInt4 : (479515291881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (479515291881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (229934915147720624518161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-70240522007 : Int) * (-70240522007 : Int) * (229934915147720624518161 : Int) = (4933730931815851308049 : Int) * 479515291881 * 479515291881 := rfl
  have hBridge8 : (q11EdgeS001G014082F04LogY * q11EdgeS001G014082F04LogY) = N3.frac (4933730931815851308049) (229934915147720624518161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G014082F04LogY ^ 2) = (q11EdgeS001G014082F04LogY * q11EdgeS001G014082F04LogY) := pow_two q11EdgeS001G014082F04LogY
  have hBridge10 : (q11EdgeS001G014082F04LogY ^ 2) = N3.frac (4933730931815851308049) (229934915147720624518161) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (229934915147720624518161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (229934915147720624518161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (4933730931815851308049 : Int) * (229934915147720624518161 : Int) = (4933730931815851308049 : Int) * 1 * 229934915147720624518161 := rfl
  have hBridge15 : (q11EdgeS001G014082F04LogP0 * (q11EdgeS001G014082F04LogY ^ 2)) = N3.frac (4933730931815851308049) (229934915147720624518161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (229934915147720624518161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (229934915147720624518161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4933730931815851308049 : Int) * 229934915147720624518161 = (4933730931815851308049 : Int) * 229934915147720624518161 := rfl
  have hBridge19 : (q11EdgeS001G014082F04LogP0 * (q11EdgeS001G014082F04LogY ^ 2)) = q11EdgeS001G014082F04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G014082F04LogY ^ 2) 0 q11EdgeS001G014082F04LogP0 q11EdgeS001G014082F04LogP1 q11EdgeS001G014082F04LogP0_exact hBridge19
theorem q11EdgeS001G014082F04LogP2_exact : (q11EdgeS001G014082F04LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G014082F04LogP2 := by
  have hBridge1 : q11EdgeS001G014082F04LogP2 = N3.frac (24341700907556508428901934484083264292186401) (52870065203989483506481913890665508773418821921) := rfl
  have hBridge2 : q11EdgeS001G014082F04LogP1 = N3.frac (4933730931815851308049) (229934915147720624518161) := rfl
  have hBridge3 : q11EdgeS001G014082F04LogY = N3.frac (-70240522007) (479515291881) := rfl
  have hInt4 : (479515291881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (479515291881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (229934915147720624518161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-70240522007 : Int) * (-70240522007 : Int) * (229934915147720624518161 : Int) = (4933730931815851308049 : Int) * 479515291881 * 479515291881 := rfl
  have hBridge8 : (q11EdgeS001G014082F04LogY * q11EdgeS001G014082F04LogY) = N3.frac (4933730931815851308049) (229934915147720624518161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G014082F04LogY ^ 2) = (q11EdgeS001G014082F04LogY * q11EdgeS001G014082F04LogY) := pow_two q11EdgeS001G014082F04LogY
  have hBridge10 : (q11EdgeS001G014082F04LogY ^ 2) = N3.frac (4933730931815851308049) (229934915147720624518161) := hBridge9.trans hBridge8
  have hInt11 : (229934915147720624518161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (229934915147720624518161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (52870065203989483506481913890665508773418821921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4933730931815851308049 : Int) * (4933730931815851308049 : Int) * (52870065203989483506481913890665508773418821921 : Int) = (24341700907556508428901934484083264292186401 : Int) * 229934915147720624518161 * 229934915147720624518161 := rfl
  have hBridge15 : (q11EdgeS001G014082F04LogP1 * (q11EdgeS001G014082F04LogY ^ 2)) = N3.frac (24341700907556508428901934484083264292186401) (52870065203989483506481913890665508773418821921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (52870065203989483506481913890665508773418821921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (52870065203989483506481913890665508773418821921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (24341700907556508428901934484083264292186401 : Int) * 52870065203989483506481913890665508773418821921 = (24341700907556508428901934484083264292186401 : Int) * 52870065203989483506481913890665508773418821921 := rfl
  have hBridge19 : (q11EdgeS001G014082F04LogP1 * (q11EdgeS001G014082F04LogY ^ 2)) = q11EdgeS001G014082F04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G014082F04LogY ^ 2) 1 q11EdgeS001G014082F04LogP1 q11EdgeS001G014082F04LogP2 q11EdgeS001G014082F04LogP1_exact hBridge19
theorem q11EdgeS001G014082F04LogP3_exact : (q11EdgeS001G014082F04LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G014082F04LogP3 := by
  have hBridge1 : q11EdgeS001G014082F04LogP3 = N3.frac (120095402700621525791603196359960065383393699374679380385979641649) (12156673956533778601206040468667104181093362792593305394058468889407281) := rfl
  have hBridge2 : q11EdgeS001G014082F04LogP2 = N3.frac (24341700907556508428901934484083264292186401) (52870065203989483506481913890665508773418821921) := rfl
  have hBridge3 : q11EdgeS001G014082F04LogY = N3.frac (-70240522007) (479515291881) := rfl
  have hInt4 : (479515291881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (479515291881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (229934915147720624518161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-70240522007 : Int) * (-70240522007 : Int) * (229934915147720624518161 : Int) = (4933730931815851308049 : Int) * 479515291881 * 479515291881 := rfl
  have hBridge8 : (q11EdgeS001G014082F04LogY * q11EdgeS001G014082F04LogY) = N3.frac (4933730931815851308049) (229934915147720624518161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G014082F04LogY ^ 2) = (q11EdgeS001G014082F04LogY * q11EdgeS001G014082F04LogY) := pow_two q11EdgeS001G014082F04LogY
  have hBridge10 : (q11EdgeS001G014082F04LogY ^ 2) = N3.frac (4933730931815851308049) (229934915147720624518161) := hBridge9.trans hBridge8
  have hInt11 : (52870065203989483506481913890665508773418821921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (229934915147720624518161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (12156673956533778601206040468667104181093362792593305394058468889407281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (24341700907556508428901934484083264292186401 : Int) * (4933730931815851308049 : Int) * (12156673956533778601206040468667104181093362792593305394058468889407281 : Int) = (120095402700621525791603196359960065383393699374679380385979641649 : Int) * 52870065203989483506481913890665508773418821921 * 229934915147720624518161 := rfl
  have hBridge15 : (q11EdgeS001G014082F04LogP2 * (q11EdgeS001G014082F04LogY ^ 2)) = N3.frac (120095402700621525791603196359960065383393699374679380385979641649) (12156673956533778601206040468667104181093362792593305394058468889407281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (12156673956533778601206040468667104181093362792593305394058468889407281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (12156673956533778601206040468667104181093362792593305394058468889407281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (120095402700621525791603196359960065383393699374679380385979641649 : Int) * 12156673956533778601206040468667104181093362792593305394058468889407281 = (120095402700621525791603196359960065383393699374679380385979641649 : Int) * 12156673956533778601206040468667104181093362792593305394058468889407281 := rfl
  have hBridge19 : (q11EdgeS001G014082F04LogP2 * (q11EdgeS001G014082F04LogY ^ 2)) = q11EdgeS001G014082F04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G014082F04LogY ^ 2) 2 q11EdgeS001G014082F04LogP2 q11EdgeS001G014082F04LogP3 q11EdgeS001G014082F04LogP2_exact hBridge19
theorem q11EdgeS001G014082F04LogP4_exact : (q11EdgeS001G014082F04LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G014082F04LogP4 := by
  have hBridge1 : q11EdgeS001G014082F04LogP4 = N3.frac (592518403072937346106420428921967242437874683147816331535799722577857470358620929332801) (2795243794674099546219962798689033467556127193968240228911659158121830190234675837667510130241) := rfl
  have hBridge2 : q11EdgeS001G014082F04LogP3 = N3.frac (120095402700621525791603196359960065383393699374679380385979641649) (12156673956533778601206040468667104181093362792593305394058468889407281) := rfl
  have hBridge3 : q11EdgeS001G014082F04LogY = N3.frac (-70240522007) (479515291881) := rfl
  have hInt4 : (479515291881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (479515291881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (229934915147720624518161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-70240522007 : Int) * (-70240522007 : Int) * (229934915147720624518161 : Int) = (4933730931815851308049 : Int) * 479515291881 * 479515291881 := rfl
  have hBridge8 : (q11EdgeS001G014082F04LogY * q11EdgeS001G014082F04LogY) = N3.frac (4933730931815851308049) (229934915147720624518161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G014082F04LogY ^ 2) = (q11EdgeS001G014082F04LogY * q11EdgeS001G014082F04LogY) := pow_two q11EdgeS001G014082F04LogY
  have hBridge10 : (q11EdgeS001G014082F04LogY ^ 2) = N3.frac (4933730931815851308049) (229934915147720624518161) := hBridge9.trans hBridge8
  have hInt11 : (12156673956533778601206040468667104181093362792593305394058468889407281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (229934915147720624518161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2795243794674099546219962798689033467556127193968240228911659158121830190234675837667510130241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (120095402700621525791603196359960065383393699374679380385979641649 : Int) * (4933730931815851308049 : Int) * (2795243794674099546219962798689033467556127193968240228911659158121830190234675837667510130241 : Int) = (592518403072937346106420428921967242437874683147816331535799722577857470358620929332801 : Int) * 12156673956533778601206040468667104181093362792593305394058468889407281 * 229934915147720624518161 := rfl
  have hBridge15 : (q11EdgeS001G014082F04LogP3 * (q11EdgeS001G014082F04LogY ^ 2)) = N3.frac (592518403072937346106420428921967242437874683147816331535799722577857470358620929332801) (2795243794674099546219962798689033467556127193968240228911659158121830190234675837667510130241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2795243794674099546219962798689033467556127193968240228911659158121830190234675837667510130241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2795243794674099546219962798689033467556127193968240228911659158121830190234675837667510130241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (592518403072937346106420428921967242437874683147816331535799722577857470358620929332801 : Int) * 2795243794674099546219962798689033467556127193968240228911659158121830190234675837667510130241 = (592518403072937346106420428921967242437874683147816331535799722577857470358620929332801 : Int) * 2795243794674099546219962798689033467556127193968240228911659158121830190234675837667510130241 := rfl
  have hBridge19 : (q11EdgeS001G014082F04LogP3 * (q11EdgeS001G014082F04LogY ^ 2)) = q11EdgeS001G014082F04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G014082F04LogY ^ 2) 3 q11EdgeS001G014082F04LogP3 q11EdgeS001G014082F04LogP4 q11EdgeS001G014082F04LogP3_exact hBridge19
theorem q11EdgeS001G014082F04LogP5_exact : (q11EdgeS001G014082F04LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G014082F04LogP5 := by
  have hBridge1 : q11EdgeS001G014082F04LogP5 = N3.frac (2923326372911083347700459442836142513477640775841475443870813196005081309954180076989172616887644688691015249) (642724144745581690891397898917580862642685913590058964433090796782225041402209663541703414438760432202156506979806801) := rfl
  have hBridge2 : q11EdgeS001G014082F04LogP4 = N3.frac (592518403072937346106420428921967242437874683147816331535799722577857470358620929332801) (2795243794674099546219962798689033467556127193968240228911659158121830190234675837667510130241) := rfl
  have hBridge3 : q11EdgeS001G014082F04LogY = N3.frac (-70240522007) (479515291881) := rfl
  have hInt4 : (479515291881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (479515291881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (229934915147720624518161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-70240522007 : Int) * (-70240522007 : Int) * (229934915147720624518161 : Int) = (4933730931815851308049 : Int) * 479515291881 * 479515291881 := rfl
  have hBridge8 : (q11EdgeS001G014082F04LogY * q11EdgeS001G014082F04LogY) = N3.frac (4933730931815851308049) (229934915147720624518161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G014082F04LogY ^ 2) = (q11EdgeS001G014082F04LogY * q11EdgeS001G014082F04LogY) := pow_two q11EdgeS001G014082F04LogY
  have hBridge10 : (q11EdgeS001G014082F04LogY ^ 2) = N3.frac (4933730931815851308049) (229934915147720624518161) := hBridge9.trans hBridge8
  have hInt11 : (2795243794674099546219962798689033467556127193968240228911659158121830190234675837667510130241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (229934915147720624518161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (642724144745581690891397898917580862642685913590058964433090796782225041402209663541703414438760432202156506979806801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (592518403072937346106420428921967242437874683147816331535799722577857470358620929332801 : Int) * (4933730931815851308049 : Int) * (642724144745581690891397898917580862642685913590058964433090796782225041402209663541703414438760432202156506979806801 : Int) = (2923326372911083347700459442836142513477640775841475443870813196005081309954180076989172616887644688691015249 : Int) * 2795243794674099546219962798689033467556127193968240228911659158121830190234675837667510130241 * 229934915147720624518161 := rfl
  have hBridge15 : (q11EdgeS001G014082F04LogP4 * (q11EdgeS001G014082F04LogY ^ 2)) = N3.frac (2923326372911083347700459442836142513477640775841475443870813196005081309954180076989172616887644688691015249) (642724144745581690891397898917580862642685913590058964433090796782225041402209663541703414438760432202156506979806801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (642724144745581690891397898917580862642685913590058964433090796782225041402209663541703414438760432202156506979806801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (642724144745581690891397898917580862642685913590058964433090796782225041402209663541703414438760432202156506979806801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2923326372911083347700459442836142513477640775841475443870813196005081309954180076989172616887644688691015249 : Int) * 642724144745581690891397898917580862642685913590058964433090796782225041402209663541703414438760432202156506979806801 = (2923326372911083347700459442836142513477640775841475443870813196005081309954180076989172616887644688691015249 : Int) * 642724144745581690891397898917580862642685913590058964433090796782225041402209663541703414438760432202156506979806801 := rfl
  have hBridge19 : (q11EdgeS001G014082F04LogP4 * (q11EdgeS001G014082F04LogY ^ 2)) = q11EdgeS001G014082F04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G014082F04LogY ^ 2) 4 q11EdgeS001G014082F04LogP4 q11EdgeS001G014082F04LogP5 q11EdgeS001G014082F04LogP4_exact hBridge19
theorem q11EdgeS001G014082F04LogP6_exact : (q11EdgeS001G014082F04LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G014082F04LogP6 := by
  have hBridge1 : q11EdgeS001G014082F04LogP6 = N3.frac (14422905749824452070462430585222784396144861284670036788987192372801351117825012246562162512103697557430765102319279007490455439201) (147784721685466634775388084305760316051744257214096022391241121639991710224630795374474929709406992558023003009513581171375948856327495812961) := rfl
  have hBridge2 : q11EdgeS001G014082F04LogP5 = N3.frac (2923326372911083347700459442836142513477640775841475443870813196005081309954180076989172616887644688691015249) (642724144745581690891397898917580862642685913590058964433090796782225041402209663541703414438760432202156506979806801) := rfl
  have hBridge3 : q11EdgeS001G014082F04LogY = N3.frac (-70240522007) (479515291881) := rfl
  have hInt4 : (479515291881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (479515291881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (229934915147720624518161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-70240522007 : Int) * (-70240522007 : Int) * (229934915147720624518161 : Int) = (4933730931815851308049 : Int) * 479515291881 * 479515291881 := rfl
  have hBridge8 : (q11EdgeS001G014082F04LogY * q11EdgeS001G014082F04LogY) = N3.frac (4933730931815851308049) (229934915147720624518161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G014082F04LogY ^ 2) = (q11EdgeS001G014082F04LogY * q11EdgeS001G014082F04LogY) := pow_two q11EdgeS001G014082F04LogY
  have hBridge10 : (q11EdgeS001G014082F04LogY ^ 2) = N3.frac (4933730931815851308049) (229934915147720624518161) := hBridge9.trans hBridge8
  have hInt11 : (642724144745581690891397898917580862642685913590058964433090796782225041402209663541703414438760432202156506979806801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (229934915147720624518161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (147784721685466634775388084305760316051744257214096022391241121639991710224630795374474929709406992558023003009513581171375948856327495812961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2923326372911083347700459442836142513477640775841475443870813196005081309954180076989172616887644688691015249 : Int) * (4933730931815851308049 : Int) * (147784721685466634775388084305760316051744257214096022391241121639991710224630795374474929709406992558023003009513581171375948856327495812961 : Int) = (14422905749824452070462430585222784396144861284670036788987192372801351117825012246562162512103697557430765102319279007490455439201 : Int) * 642724144745581690891397898917580862642685913590058964433090796782225041402209663541703414438760432202156506979806801 * 229934915147720624518161 := rfl
  have hBridge15 : (q11EdgeS001G014082F04LogP5 * (q11EdgeS001G014082F04LogY ^ 2)) = N3.frac (14422905749824452070462430585222784396144861284670036788987192372801351117825012246562162512103697557430765102319279007490455439201) (147784721685466634775388084305760316051744257214096022391241121639991710224630795374474929709406992558023003009513581171375948856327495812961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (147784721685466634775388084305760316051744257214096022391241121639991710224630795374474929709406992558023003009513581171375948856327495812961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (147784721685466634775388084305760316051744257214096022391241121639991710224630795374474929709406992558023003009513581171375948856327495812961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (14422905749824452070462430585222784396144861284670036788987192372801351117825012246562162512103697557430765102319279007490455439201 : Int) * 147784721685466634775388084305760316051744257214096022391241121639991710224630795374474929709406992558023003009513581171375948856327495812961 = (14422905749824452070462430585222784396144861284670036788987192372801351117825012246562162512103697557430765102319279007490455439201 : Int) * 147784721685466634775388084305760316051744257214096022391241121639991710224630795374474929709406992558023003009513581171375948856327495812961 := rfl
  have hBridge19 : (q11EdgeS001G014082F04LogP5 * (q11EdgeS001G014082F04LogY ^ 2)) = q11EdgeS001G014082F04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G014082F04LogY ^ 2) 5 q11EdgeS001G014082F04LogP5 q11EdgeS001G014082F04LogP6 q11EdgeS001G014082F04LogP5_exact hBridge19
def q11EdgeS001G014082F04LogPositive : QI := ⟨((4248288209235 : Rat) / 1099511627776), ((2124144104651 : Rat) / 549755813888)⟩
theorem q11EdgeS001G014082F04LogPositive_exact : logPos q11EdgeS001G014082F04LogArgument q11EdgeS001G014082F04LogK = q11EdgeS001G014082F04LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G014082F04LogArgument q11EdgeS001G014082F04LogK q11EdgeS001G014082F04LogDown q11EdgeS001G014082F04LogUp q11EdgeS001G014082F04LogY q11EdgeS001G014082F04LogH0 q11EdgeS001G014082F04LogP6 q11EdgeS001G014082F04LogPositive
    q11EdgeS001G014082F04LogDown_exact q11EdgeS001G014082F04LogUp_exact q11EdgeS001G014082F04LogY_exact q11EdgeS001G014082F04LogH0_exact q11EdgeS001G014082F04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G014082F04LogDown = N3.frac (204637384937) (274877906944) := rfl
  have hBridge5 : q11EdgeS001G014082F04LogUp = N3.frac (818549539749) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G014082F04LogY = N3.frac (-70240522007) (479515291881) := rfl
  have hBridge7 : q11EdgeS001G014082F04LogH0 = N3.frac (83080592932338146138212031028184526830844023978454923690331199090895829106436550866515379880428891750950364219965244484) (82482931909016316997729397027756210705811358910724233768913318920385546979950240154518604852974255465943418395741872795) := rfl
  have hBridge8 : q11EdgeS001G014082F04LogP6 = N3.frac (14422905749824452070462430585222784396144861284670036788987192372801351117825012246562162512103697557430765102319279007490455439201) (147784721685466634775388084305760316051744257214096022391241121639991710224630795374474929709406992558023003009513581171375948856327495812961) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (204637384937 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 204637384936 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G014082F04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (479515291881 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 479515291880 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-70240522007 : Int) * 1 < (0 : Int) * 479515291881 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 70240522006 rfl
  have hBridge16 : q11EdgeS001G014082F04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G014082F04LogY) = N3.frac (70240522007) (479515291881) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-70240522007) (479515291881))
  have hInt18 : (479515291881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (82482931909016316997729397027756210705811358910724233768913318920385546979950240154518604852974255465943418395741872795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (39551827169552607780757833430018653235107670791001181176800546826297115361144677462550035347118853200730517927065068900827998277395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-70240522007 : Int) * (83080592932338146138212031028184526830844023978454923690331199090895829106436550866515379880428891750950364219965244484 : Int) * (39551827169552607780757833430018653235107670791001181176800546826297115361144677462550035347118853200730517927065068900827998277395 : Int) = (-5835624216218506215786664229067362094118781632643098761328214242862766877695167696488648459895230599631249821157134143953537359388 : Int) * 479515291881 * 82482931909016316997729397027756210705811358910724233768913318920385546979950240154518604852974255465943418395741872795 := rfl
  have hBridge22 : (q11EdgeS001G014082F04LogY * q11EdgeS001G014082F04LogH0) = N3.frac (-5835624216218506215786664229067362094118781632643098761328214242862766877695167696488648459895230599631249821157134143953537359388) (39551827169552607780757833430018653235107670791001181176800546826297115361144677462550035347118853200730517927065068900827998277395) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (39551827169552607780757833430018653235107670791001181176800546826297115361144677462550035347118853200730517927065068900827998277395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (39551827169552607780757833430018653235107670791001181176800546826297115361144677462550035347118853200730517927065068900827998277395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-5835624216218506215786664229067362094118781632643098761328214242862766877695167696488648459895230599631249821157134143953537359388 : Int) * (39551827169552607780757833430018653235107670791001181176800546826297115361144677462550035347118853200730517927065068900827998277395 : Int) = (-11671248432437012431573328458134724188237563265286197522656428485725533755390335392977296919790461199262499642314268287907074718776 : Int) * 1 * 39551827169552607780757833430018653235107670791001181176800546826297115361144677462550035347118853200730517927065068900827998277395 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G014082F04LogY * q11EdgeS001G014082F04LogH0)) = N3.frac (-11671248432437012431573328458134724188237563265286197522656428485725533755390335392977296919790461199262499642314268287907074718776) (39551827169552607780757833430018653235107670791001181176800546826297115361144677462550035347118853200730517927065068900827998277395) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (479515291881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (147784721685466634775388084305760316051744257214096022391241121639991710224630795374474929709406992558023003009513581171375948856327495812961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (70865033954558883650007042120926093201178956997182794084497098021050450330784207919452530616723252547882795116419046295225923998225207288477799297869641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (70240522007 : Int) * (14422905749824452070462430585222784396144861284670036788987192372801351117825012246562162512103697557430765102319279007490455439201 : Int) * (70865033954558883650007042120926093201178956997182794084497098021050450330784207919452530616723252547882795116419046295225923998225207288477799297869641 : Int) = (1013072428725431262042033070188050876375229335025828010810354501102895851430921822679694086024930172148787802548304923866006453119650690996407 : Int) * 479515291881 * 147784721685466634775388084305760316051744257214096022391241121639991710224630795374474929709406992558023003009513581171375948856327495812961 := rfl
  have hBridge32 : ((-q11EdgeS001G014082F04LogY) * q11EdgeS001G014082F04LogP6) = N3.frac (1013072428725431262042033070188050876375229335025828010810354501102895851430921822679694086024930172148787802548304923866006453119650690996407) (70865033954558883650007042120926093201178956997182794084497098021050450330784207919452530616723252547882795116419046295225923998225207288477799297869641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (479515291881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (479515291881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (229934915147720624518161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-70240522007 : Int) * (-70240522007 : Int) * (229934915147720624518161 : Int) = (4933730931815851308049 : Int) * 479515291881 * 479515291881 := rfl
  have hBridge37 : (q11EdgeS001G014082F04LogY * q11EdgeS001G014082F04LogY) = N3.frac (4933730931815851308049) (229934915147720624518161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G014082F04LogY ^ 2) = (q11EdgeS001G014082F04LogY * q11EdgeS001G014082F04LogY) := pow_two q11EdgeS001G014082F04LogY
  have hBridge39 : (q11EdgeS001G014082F04LogY ^ 2) = N3.frac (4933730931815851308049) (229934915147720624518161) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (229934915147720624518161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (229934915147720624518161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 229934915147720624518161 - (4933730931815851308049 : Int) * 1) * (229934915147720624518161 : Int) = (225001184215904773210112 : Int) * 1 * 229934915147720624518161 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G014082F04LogY ^ 2)) = N3.frac (225001184215904773210112) (229934915147720624518161) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (70865033954558883650007042120926093201178956997182794084497098021050450330784207919452530616723252547882795116419046295225923998225207288477799297869641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (229934915147720624518161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (69344477540665977475682546055121320317105726537121030166779894215938662859243680325258969268684453085658764387278560041468958696503581865164656210870272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (225001184215904773210112 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1013072428725431262042033070188050876375229335025828010810354501102895851430921822679694086024930172148787802548304923866006453119650690996407 : Int) * 229934915147720624518161 * (69344477540665977475682546055121320317105726537121030166779894215938662859243680325258969268684453085658764387278560041468958696503581865164656210870272 : Int) = (1013072428725431262042033070188050876375229335025828010810354501102895851430921822679694086024930172148787802548304923866006453119650690996407 : Int) * 70865033954558883650007042120926093201178956997182794084497098021050450330784207919452530616723252547882795116419046295225923998225207288477799297869641 * (225001184215904773210112 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G014082F04LogY) * q11EdgeS001G014082F04LogP6) / ((1 : Rat) - (q11EdgeS001G014082F04LogY ^ 2))) = N3.frac (1013072428725431262042033070188050876375229335025828010810354501102895851430921822679694086024930172148787802548304923866006453119650690996407) (69344477540665977475682546055121320317105726537121030166779894215938662859243680325258969268684453085658764387278560041468958696503581865164656210870272) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (69344477540665977475682546055121320317105726537121030166779894215938662859243680325258969268684453085658764387278560041468958696503581865164656210870272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (34672238770332988737841273027560660158552863268560515083389947107969331429621840162629484634342226542829382193639280020734479348251790932582328105435136 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (1013072428725431262042033070188050876375229335025828010810354501102895851430921822679694086024930172148787802548304923866006453119650690996407 : Int) * (34672238770332988737841273027560660158552863268560515083389947107969331429621840162629484634342226542829382193639280020734479348251790932582328105435136 : Int) = (1013072428725431262042033070188050876375229335025828010810354501102895851430921822679694086024930172148787802548304923866006453119650690996407 : Int) * 1 * 69344477540665977475682546055121320317105726537121030166779894215938662859243680325258969268684453085658764387278560041468958696503581865164656210870272 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G014082F04LogY) * q11EdgeS001G014082F04LogP6) / ((1 : Rat) - (q11EdgeS001G014082F04LogY ^ 2)))) = N3.frac (1013072428725431262042033070188050876375229335025828010810354501102895851430921822679694086024930172148787802548304923866006453119650690996407) (34672238770332988737841273027560660158552863268560515083389947107969331429621840162629484634342226542829382193639280020734479348251790932582328105435136) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (6 : Rat) = N3.frac (6) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (6 : Int)
  have hBridge61 : (q11EdgeS001G014082F04LogK : Rat) = (6 : Rat) := by simp only [q11EdgeS001G014082F04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS001G014082F04LogK : Rat) = N3.frac (6) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (6 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G014082F04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((818549539749 : Int) * 274877906944 - (204637384937 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge71 : (q11EdgeS001G014082F04LogUp - q11EdgeS001G014082F04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (818549539748 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (204637384937 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 274877906944 * (818549539748 : Int) = (1 : Int) * 1099511627776 * (204637384937 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G014082F04LogUp - q11EdgeS001G014082F04LogDown) / q11EdgeS001G014082F04LogDown) = N3.frac (1) (818549539748) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (39551827169552607780757833430018653235107670791001181176800546826297115361144677462550035347118853200730517927065068900827998277395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (34672238770332988737841273027560660158552863268560515083389947107969331429621840162629484634342226542829382193639280020734479348251790932582328105435136 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (13348811926578200664068890115610854161042852358395798307105129636568192600404408462612351584221757218989312144551122807982774549076939509044196320592527360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-11671248432437012431573328458134724188237563265286197522656428485725533755390335392977296919790461199262499642314268287907074718776 : Int) * 34672238770332988737841273027560660158552863268560515083389947107969331429621840162629484634342226542829382193639280020734479348251790932582328105435136 - (1013072428725431262042033070188050876375229335025828010810354501102895851430921822679694086024930172148787802548304923866006453119650690996407 : Int) * 39551827169552607780757833430018653235107670791001181176800546826297115361144677462550035347118853200730517927065068900827998277395) * (13348811926578200664068890115610854161042852358395798307105129636568192600404408462612351584221757218989312144551122807982774549076939509044196320592527360 : Int) = (-3939067078254557957675650399447828397268864726762879409423877859348512898539341582797627396581097279295088450562350305569042857551429756767219117772811063 : Int) * 39551827169552607780757833430018653235107670791001181176800546826297115361144677462550035347118853200730517927065068900827998277395 * 34672238770332988737841273027560660158552863268560515083389947107969331429621840162629484634342226542829382193639280020734479348251790932582328105435136 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G014082F04LogY * q11EdgeS001G014082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G014082F04LogY) * q11EdgeS001G014082F04LogP6) / ((1 : Rat) - (q11EdgeS001G014082F04LogY ^ 2))))) = N3.frac (-3939067078254557957675650399447828397268864726762879409423877859348512898539341582797627396581097279295088450562350305569042857551429756767219117772811063) (13348811926578200664068890115610854161042852358395798307105129636568192600404408462612351584221757218989312144551122807982774549076939509044196320592527360) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (6 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G014082F04LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (13348811926578200664068890115610854161042852358395798307105129636568192600404408462612351584221757218989312144551122807982774549076939509044196320592527360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (1273041908891506258398903857766232887367520557250575857840073550850695858040276380788073690817046853922778334097969322965886549861616087822360641536000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-3939067078254557957675650399447828397268864726762879409423877859348512898539341582797627396581097279295088450562350305569042857551429756767219117772811063 : Int) * 500000000000000000000 + (2079441541679835928251 : Int) * 13348811926578200664068890115610854161042852358395798307105129636568192600404408462612351584221757218989312144551122807982774549076939509044196320592527360) * (1273041908891506258398903857766232887367520557250575857840073550850695858040276380788073690817046853922778334097969322965886549861616087822360641536000000000000000000000 : Int) = (4918773748983512003748726215179482854592972270252257688560236962540600986179370318574244711076729077372137872222172874100938119297348691989367790501077081767532612632697 : Int) * 13348811926578200664068890115610854161042852358395798307105129636568192600404408462612351584221757218989312144551122807982774549076939509044196320592527360 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G014082F04LogY * q11EdgeS001G014082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G014082F04LogY) * q11EdgeS001G014082F04LogP6) / ((1 : Rat) - (q11EdgeS001G014082F04LogY ^ 2))))) + ((q11EdgeS001G014082F04LogK : Rat) * L2.lo)) = N3.frac (4918773748983512003748726215179482854592972270252257688560236962540600986179370318574244711076729077372137872222172874100938119297348691989367790501077081767532612632697) (1273041908891506258398903857766232887367520557250575857840073550850695858040276380788073690817046853922778334097969322965886549861616087822360641536000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (39551827169552607780757833430018653235107670791001181176800546826297115361144677462550035347118853200730517927065068900827998277395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (34672238770332988737841273027560660158552863268560515083389947107969331429621840162629484634342226542829382193639280020734479348251790932582328105435136 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (13348811926578200664068890115610854161042852358395798307105129636568192600404408462612351584221757218989312144551122807982774549076939509044196320592527360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-11671248432437012431573328458134724188237563265286197522656428485725533755390335392977296919790461199262499642314268287907074718776 : Int) * 34672238770332988737841273027560660158552863268560515083389947107969331429621840162629484634342226542829382193639280020734479348251790932582328105435136 + (1013072428725431262042033070188050876375229335025828010810354501102895851430921822679694086024930172148787802548304923866006453119650690996407 : Int) * 39551827169552607780757833430018653235107670791001181176800546826297115361144677462550035347118853200730517927065068900827998277395) * (13348811926578200664068890115610854161042852358395798307105129636568192600404408462612351584221757218989312144551122807982774549076939509044196320592527360 : Int) = (-3939067077474492187557068327675462933224065551953952821453990291024539932690111777195817593117732833055892218007783697606848066174604787865088085705577673 : Int) * 39551827169552607780757833430018653235107670791001181176800546826297115361144677462550035347118853200730517927065068900827998277395 * 34672238770332988737841273027560660158552863268560515083389947107969331429621840162629484634342226542829382193639280020734479348251790932582328105435136 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G014082F04LogY * q11EdgeS001G014082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G014082F04LogY) * q11EdgeS001G014082F04LogP6) / ((1 : Rat) - (q11EdgeS001G014082F04LogY ^ 2))))) = N3.frac (-3939067077474492187557068327675462933224065551953952821453990291024539932690111777195817593117732833055892218007783697606848066174604787865088085705577673) (13348811926578200664068890115610854161042852358395798307105129636568192600404408462612351584221757218989312144551122807982774549076939509044196320592527360) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (13348811926578200664068890115610854161042852358395798307105129636568192600404408462612351584221757218989312144551122807982774549076939509044196320592527360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (818549539748 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (13348811926578200664068890115610854161042852358395798307105129636568192600404408462612351584221757218989312144551122807982774549076939509044196320592527360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-3939067077474492187557068327675462933224065551953952821453990291024539932690111777195817593117732833055892218007783697606848066174604787865088085705577673 : Int) * 818549539748 + (1 : Int) * 13348811926578200664068890115610854161042852358395798307105129636568192600404408462612351584221757218989312144551122807982774549076939509044196320592527360) * (13348811926578200664068890115610854161042852358395798307105129636568192600404408462612351584221757218989312144551122807982774549076939509044196320592527360 : Int) = (-3939067077458184302354802148727955410087001972403736625125726176696373935006860957683313053710425249064258347704856097817482992492072667552522723042481353 : Int) * 13348811926578200664068890115610854161042852358395798307105129636568192600404408462612351584221757218989312144551122807982774549076939509044196320592527360 * 818549539748 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G014082F04LogY * q11EdgeS001G014082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G014082F04LogY) * q11EdgeS001G014082F04LogP6) / ((1 : Rat) - (q11EdgeS001G014082F04LogY ^ 2))))) + ((q11EdgeS001G014082F04LogUp - q11EdgeS001G014082F04LogDown) / q11EdgeS001G014082F04LogDown)) = N3.frac (-3939067077458184302354802148727955410087001972403736625125726176696373935006860957683313053710425249064258347704856097817482992492072667552522723042481353) (13348811926578200664068890115610854161042852358395798307105129636568192600404408462612351584221757218989312144551122807982774549076939509044196320592527360) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (6 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G014082F04LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (13348811926578200664068890115610854161042852358395798307105129636568192600404408462612351584221757218989312144551122807982774549076939509044196320592527360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (1273041908891506258398903857766232887367520557250575857840073550850695858040276380788073690817046853922778334097969322965886549861616087822360641536000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-3939067077458184302354802148727955410087001972403736625125726176696373935006860957683313053710425249064258347704856097817482992492072667552522723042481353 : Int) * 250000000000000000000 + (1039720770839917964127 : Int) * 13348811926578200664068890115610854161042852358395798307105129636568192600404408462612351584221757218989312144551122807982774549076939509044196320592527360) * (1273041908891506258398903857766232887367520557250575857840073550850695858040276380788073690817046853922778334097969322965886549861616087822360641536000000000000000000000 : Int) = (4918773749059460113890570117984748490194614506490051411596469796097969622632532645666770526894857518325059187640685671558203566716197094590857147688805138394259256950663 : Int) * 13348811926578200664068890115610854161042852358395798307105129636568192600404408462612351584221757218989312144551122807982774549076939509044196320592527360 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G014082F04LogY * q11EdgeS001G014082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G014082F04LogY) * q11EdgeS001G014082F04LogP6) / ((1 : Rat) - (q11EdgeS001G014082F04LogY ^ 2))))) + ((q11EdgeS001G014082F04LogUp - q11EdgeS001G014082F04LogDown) / q11EdgeS001G014082F04LogDown)) + ((q11EdgeS001G014082F04LogK : Rat) * L2.hi)) = N3.frac (4918773749059460113890570117984748490194614506490051411596469796097969622632532645666770526894857518325059187640685671558203566716197094590857147688805138394259256950663) (1273041908891506258398903857766232887367520557250575857840073550850695858040276380788073690817046853922778334097969322965886549861616087822360641536000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (1273041908891506258398903857766232887367520557250575857840073550850695858040276380788073690817046853922778334097969322965886549861616087822360641536000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (4248288209235 : Int) * 1273041908891506258398903857766232887367520557250575857840073550850695858040276380788073690817046853922778334097969322965886549861616087822360641536000000000000000000000 ≤ (4918773748983512003748726215179482854592972270252257688560236962540600986179370318574244711076729077372137872222172874100938119297348691989367790501077081767532612632697 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 916162231722926741914173124874697330991827011947396147107709195832815843634951779364162432499356455179757009683254171498390892371250397664613070507634142942739270991872 rfl
  have hInt115 : (4918773748983512003748726215179482854592972270252257688560236962540600986179370318574244711076729077372137872222172874100938119297348691989367790501077081767532612632697 : Int) * 1099511627776 < ((4248288209235 : Int)+1) * 1273041908891506258398903857766232887367520557250575857840073550850695858040276380788073690817046853922778334097969322965886549861616087822360641536000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 356879677168579516484730732891535556375693545303179710732364355017880014405324601423911258317690398743021324414715151467495657490365690157747571028365857057260729008127 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G014082F04LogY * q11EdgeS001G014082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G014082F04LogY) * q11EdgeS001G014082F04LogP6) / ((1 : Rat) - (q11EdgeS001G014082F04LogY ^ 2))))) + ((q11EdgeS001G014082F04LogK : Rat) * L2.lo))) = N3.frac (4248288209235) 1099511627776 := root129_rdn_cert (4248288209235 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (1273041908891506258398903857766232887367520557250575857840073550850695858040276380788073690817046853922778334097969322965886549861616087822360641536000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((4248288209302 : Int)-1) * 1273041908891506258398903857766232887367520557250575857840073550850695858040276380788073690817046853922778334097969322965886549861616087822360641536000000000000000000000 < (4918773749059460113890570117984748490194614506490051411596469796097969622632532645666770526894857518325059187640685671558203566716197094590857147688805138394259256950663 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 401226453453237511104870256740239029344780859893061381262120985592970657239915760844070120561880194532519576542604744968823409245544764807571882008950463579717252415487 rfl
  have hInt119 : (4918773749059460113890570117984748490194614506490051411596469796097969622632532645666770526894857518325059187640685671558203566716197094590857147688805138394259256950663 : Int) * 1099511627776 ≤ (4248288209302 : Int) * 1273041908891506258398903857766232887367520557250575857840073550850695858040276380788073690817046853922778334097969322965886549861616087822360641536000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 871815455438268747294033601025993858022739697357514476577952565257725200800360619944003570255166659390258757555364577997063140616071323014788759527049536420282747584512 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G014082F04LogY * q11EdgeS001G014082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G014082F04LogY) * q11EdgeS001G014082F04LogP6) / ((1 : Rat) - (q11EdgeS001G014082F04LogY ^ 2))))) + ((q11EdgeS001G014082F04LogUp - q11EdgeS001G014082F04LogDown) / q11EdgeS001G014082F04LogDown)) + ((q11EdgeS001G014082F04LogK : Rat) * L2.hi))) = N3.frac (4248288209302) 1099511627776 := root129_rup_cert (4248288209302 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G014082F04LogPositive.lo = N3.frac (4248288209235) (1099511627776) := rfl
  have hBridge122 : q11EdgeS001G014082F04LogPositive.hi = N3.frac (2124144104651) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (4248288209235 : Int) * 1099511627776 = (4248288209235 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G014082F04LogY * q11EdgeS001G014082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G014082F04LogY) * q11EdgeS001G014082F04LogP6) / ((1 : Rat) - (q11EdgeS001G014082F04LogY ^ 2))))) + ((q11EdgeS001G014082F04LogK : Rat) * L2.lo))) = q11EdgeS001G014082F04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (4248288209302 : Int) * 549755813888 = (2124144104651 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G014082F04LogY * q11EdgeS001G014082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G014082F04LogY) * q11EdgeS001G014082F04LogP6) / ((1 : Rat) - (q11EdgeS001G014082F04LogY ^ 2))))) + ((q11EdgeS001G014082F04LogUp - q11EdgeS001G014082F04LogDown) / q11EdgeS001G014082F04LogDown)) + ((q11EdgeS001G014082F04LogK : Rat) * L2.hi))) = q11EdgeS001G014082F04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G014082F04LogValue : QI := ⟨((4248288209235 : Rat) / 1099511627776), ((2124144104651 : Rat) / 549755813888)⟩
theorem q11EdgeS001G014082F04LogValue_exact : logI q11EdgeS001G014082F04LogArgument = q11EdgeS001G014082F04LogValue := by
  refine q11LogI082_exact q11EdgeS001G014082F04LogArgument q11EdgeS001G014082F04LogK q11EdgeS001G014082F04LogPositive q11EdgeS001G014082F04LogValue q11EdgeS001G014082F04LogK_exact q11EdgeS001G014082F04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G014082F04LogArgument = N3.frac (7470734261345625655091582690225125352521) (156797152873339593881901886338025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (156797152873339593881901886338025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 156797152873339593881901886338024999999 rfl
  have hInt7 : (0 : Int) * 156797152873339593881901886338025000000 < (7470734261345625655091582690225125352521 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7470734261345625655091582690225125352520 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G014082F04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G014082F04LogPositive.lo = N3.frac (4248288209235) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G014082F04LogPositive.hi = N3.frac (2124144104651) (549755813888) := rfl
  have hBridge11 : q11EdgeS001G014082F04LogValue.lo = N3.frac (4248288209235) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G014082F04LogValue.hi = N3.frac (2124144104651) (549755813888) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (4248288209235 : Int) * 1099511627776 = (4248288209235 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G014082F04LogPositive.lo = q11EdgeS001G014082F04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2124144104651 : Int) * 549755813888 = (2124144104651 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS001G014082F04LogPositive.hi = q11EdgeS001G014082F04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G014082F04AtanMagnitude : Rat := ((86425117025822370461 : Rat) / 1197250357500000000)
def q11EdgeS001G014082F04AtanReduced : Rat := ((1197250357500000000 : Rat) / 86425117025822370461)
def q11EdgeS001G014082F04AtanRatio : Rat := ((1197250357500000000 : Rat) / 86425117025822370461)
def q11EdgeS001G014082F04AtanDown : Rat := ((7615787717 : Rat) / 549755813888)
def q11EdgeS001G014082F04AtanUp : Rat := ((15231575435 : Rat) / 1099511627776)
def q11EdgeS001G014082F04AtanIndex : Nat := 0
theorem q11EdgeS001G014082F04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G014082F04AtanArgument = q11EdgeS001G014082F04AtanMagnitude := by
  have hBridge1 : q11EdgeS001G014082F04AtanArgument = N3.frac (86425117025822370461) (1197250357500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1197250357500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1197250357499999999 rfl
  have hInt5 : (0 : Int) * 1197250357500000000 ≤ (86425117025822370461 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 86425117025822370461 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G014082F04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G014082F04AtanMagnitude = N3.frac (86425117025822370461) (1197250357500000000) := rfl
  have hInt8 : (1197250357500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1197250357500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (86425117025822370461 : Int) * 1197250357500000000 = (86425117025822370461 : Int) * 1197250357500000000 := rfl
  have hBridge11 : q11EdgeS001G014082F04AtanArgument = q11EdgeS001G014082F04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G014082F04AtanReduced_exact : q11AtanPArg082 q11EdgeS001G014082F04AtanMagnitude = q11EdgeS001G014082F04AtanReduced := by
  have hBridge1 : q11EdgeS001G014082F04AtanMagnitude = N3.frac (86425117025822370461) (1197250357500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1197250357500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1197250357499999999 rfl
  have hInt5 : (1 : Int) * 1197250357500000000 < (86425117025822370461 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 85227866668322370460 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G014082F04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1197250357500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (86425117025822370461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (86425117025822370461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1197250357500000000 * (86425117025822370461 : Int) = (1197250357500000000 : Int) * 1 * (86425117025822370461 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G014082F04AtanMagnitude) = N3.frac (1197250357500000000) (86425117025822370461) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G014082F04AtanReduced = N3.frac (1197250357500000000) (86425117025822370461) := rfl
  have hInt14 : (86425117025822370461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (86425117025822370461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1197250357500000000 : Int) * 86425117025822370461 = (1197250357500000000 : Int) * 86425117025822370461 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G014082F04AtanMagnitude) = q11EdgeS001G014082F04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G014082F04AtanIndex_exact : atIdx q11EdgeS001G014082F04AtanReduced = q11EdgeS001G014082F04AtanIndex := by
  have hBridge1 : q11EdgeS001G014082F04AtanReduced = N3.frac (1197250357500000000) (86425117025822370461) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (86425117025822370461 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 86425117025822370460 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (1197250357500000000 : Int) * 8 < (1 : Int) * 86425117025822370461 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 76847114165822370460 rfl
  have hBridge13 : q11EdgeS001G014082F04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G014082F04AtanIndex]
theorem q11EdgeS001G014082F04AtanRatio_exact : (q11EdgeS001G014082F04AtanReduced - (q11EdgeS001G014082F04AtanIndex : Rat) / 4) / (1 + q11EdgeS001G014082F04AtanReduced * ((q11EdgeS001G014082F04AtanIndex : Rat) / 4)) = q11EdgeS001G014082F04AtanRatio := by
  have hBridge1 : q11EdgeS001G014082F04AtanReduced = N3.frac (1197250357500000000) (86425117025822370461) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G014082F04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G014082F04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G014082F04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G014082F04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (86425117025822370461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (86425117025822370461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1197250357500000000 : Int) * 1 - (0 : Int) * 86425117025822370461) * (86425117025822370461 : Int) = (1197250357500000000 : Int) * 86425117025822370461 * 1 := rfl
  have hBridge16 : (q11EdgeS001G014082F04AtanReduced - ((q11EdgeS001G014082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (1197250357500000000) (86425117025822370461) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (86425117025822370461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1197250357500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 86425117025822370461 * 1 := rfl
  have hBridge22 : (q11EdgeS001G014082F04AtanReduced * ((q11EdgeS001G014082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G014082F04AtanReduced * ((q11EdgeS001G014082F04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (86425117025822370461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (86425117025822370461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1197250357500000000 : Int) * 1 * (86425117025822370461 : Int) = (1197250357500000000 : Int) * 86425117025822370461 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G014082F04AtanReduced - ((q11EdgeS001G014082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G014082F04AtanReduced * ((q11EdgeS001G014082F04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (1197250357500000000) (86425117025822370461) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G014082F04AtanRatio = N3.frac (1197250357500000000) (86425117025822370461) := rfl
  have hInt35 : (86425117025822370461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (86425117025822370461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (1197250357500000000 : Int) * 86425117025822370461 = (1197250357500000000 : Int) * 86425117025822370461 := rfl
  have hBridge38 : ((q11EdgeS001G014082F04AtanReduced - ((q11EdgeS001G014082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G014082F04AtanReduced * ((q11EdgeS001G014082F04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G014082F04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G014082F04AtanDown_exact : rdn q11EdgeS001G014082F04AtanRatio = q11EdgeS001G014082F04AtanDown := by
  have hBridge1 : q11EdgeS001G014082F04AtanRatio = N3.frac (1197250357500000000) (86425117025822370461) := rfl
  have hInt2 : 0 < (86425117025822370461 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (15231575434 : Int) * 86425117025822370461 ≤ (1197250357500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 59131768358585144926 rfl
  have hInt4 : (1197250357500000000 : Int) * 1099511627776 < ((15231575434 : Int)+1) * 86425117025822370461 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27293348667237225534 rfl
  have hBridge5 : (rdn q11EdgeS001G014082F04AtanRatio) = N3.frac (15231575434) 1099511627776 := root129_rdn_cert (15231575434 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G014082F04AtanDown = N3.frac (7615787717) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (15231575434 : Int) * 549755813888 = (7615787717 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G014082F04AtanRatio) = q11EdgeS001G014082F04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G014082F04AtanUp_exact : rup q11EdgeS001G014082F04AtanRatio = q11EdgeS001G014082F04AtanUp := by
  have hBridge1 : q11EdgeS001G014082F04AtanRatio = N3.frac (1197250357500000000) (86425117025822370461) := rfl
  have hInt2 : 0 < (86425117025822370461 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((15231575435 : Int)-1) * 86425117025822370461 < (1197250357500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 59131768358585144925 rfl
  have hInt4 : (1197250357500000000 : Int) * 1099511627776 ≤ (15231575435 : Int) * 86425117025822370461 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 27293348667237225535 rfl
  have hBridge5 : (rup q11EdgeS001G014082F04AtanRatio) = N3.frac (15231575435) 1099511627776 := root129_rup_cert (15231575435 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G014082F04AtanUp = N3.frac (15231575435) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (15231575435 : Int) * 1099511627776 = (15231575435 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G014082F04AtanRatio) = q11EdgeS001G014082F04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G014082F04AtanH0 : Rat := ((8737230011898176638683212285896654350037804000354326141074708885570358913235030024324483568530312551917560117113158149917 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS001G014082F04AtanH1 : Rat := ((9635863272375310996677721231312903417753502316190234999838387127957008966575159042953260127450587 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS001G014082F04AtanH2 : Rat := ((19129018772613883863313664227949259898912822523239374825486019482770877037 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS001G014082F04AtanH3 : Rat := ((9041691822061834985594921087784447681817165224655 : Rat) / (693 * 2 ^ 156))
def q11EdgeS001G014082F04AtanH4 : Rat := ((3324024001937276557793183 : Rat) / (99 * 2 ^ 78))
def q11EdgeS001G014082F04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G014082F04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G014082F04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G014082F04AtanP1 : Rat := ((58000222550408072089 : Rat) / (1 * 2 ^ 78))
def q11EdgeS001G014082F04AtanP2 : Rat := ((3364025815896865046457053336729820823921 : Rat) / (1 * 2 ^ 156))
def q11EdgeS001G014082F04AtanP3 : Rat := ((195114245987336265583968145675608508812946122030763143640969 : Rat) / (1 * 2 ^ 234))
def q11EdgeS001G014082F04AtanP4 : Rat := ((11316669690020568563509770338738422303939813279481194111775361735940727285814241 : Rat) / (1 * 2 ^ 312))
def q11EdgeS001G014082F04AtanP5 : Rat := ((656369360550650507802030164612896541018432137629487519557948388008723187548399434923036067390819449 : Rat) / (1 * 2 ^ 390))
def q11EdgeS001G014082F04AtanP6 : Rat := ((38069568987206766015903759032388819226908866202416771366715684606025136574401458343195948176359788751110891421975258961 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS001G014082F04AtanH6_exact : hsum (-q11EdgeS001G014082F04AtanDown ^ 2) 6 0 = q11EdgeS001G014082F04AtanH6 := by
  have hBridge1 : q11EdgeS001G014082F04AtanDown = N3.frac (7615787717) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7615787717 : Int) * (7615787717 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (58000222550408072089 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G014082F04AtanDown * q11EdgeS001G014082F04AtanDown) = N3.frac (58000222550408072089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G014082F04AtanDown ^ 2) = (q11EdgeS001G014082F04AtanDown * q11EdgeS001G014082F04AtanDown) := pow_two q11EdgeS001G014082F04AtanDown
  have hBridge8 : (q11EdgeS001G014082F04AtanDown ^ 2) = N3.frac (58000222550408072089) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G014082F04AtanDown ^ 2)) = N3.frac (-58000222550408072089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (58000222550408072089) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G014082F04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G014082F04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G014082F04AtanH5_exact : hsum (-q11EdgeS001G014082F04AtanDown ^ 2) 5 1 = q11EdgeS001G014082F04AtanH5 := by
  have hBridge1 : q11EdgeS001G014082F04AtanDown = N3.frac (7615787717) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7615787717 : Int) * (7615787717 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (58000222550408072089 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G014082F04AtanDown * q11EdgeS001G014082F04AtanDown) = N3.frac (58000222550408072089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G014082F04AtanDown ^ 2) = (q11EdgeS001G014082F04AtanDown * q11EdgeS001G014082F04AtanDown) := pow_two q11EdgeS001G014082F04AtanDown
  have hBridge8 : (q11EdgeS001G014082F04AtanDown ^ 2) = N3.frac (58000222550408072089) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G014082F04AtanDown ^ 2)) = N3.frac (-58000222550408072089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (58000222550408072089) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G014082F04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G014082F04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-58000222550408072089 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G014082F04AtanDown ^ 2)) * q11EdgeS001G014082F04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G014082F04AtanDown ^ 2)) * q11EdgeS001G014082F04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G014082F04AtanDown ^ 2)) * q11EdgeS001G014082F04AtanH6)) = q11EdgeS001G014082F04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G014082F04AtanDown ^ 2) 5 0 q11EdgeS001G014082F04AtanH6 q11EdgeS001G014082F04AtanH5 q11EdgeS001G014082F04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_658d65f8759081d6 : q11EdgeS001G014082F04AtanH4 = N3.frac (3324024001937276557793183) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G014082F04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G014082F04AtanH4_exact : hsum (-q11EdgeS001G014082F04AtanDown ^ 2) 4 2 = q11EdgeS001G014082F04AtanH4 := by
  have hBridge1 : q11EdgeS001G014082F04AtanDown = N3.frac (7615787717) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7615787717 : Int) * (7615787717 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (58000222550408072089 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G014082F04AtanDown * q11EdgeS001G014082F04AtanDown) = N3.frac (58000222550408072089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G014082F04AtanDown ^ 2) = (q11EdgeS001G014082F04AtanDown * q11EdgeS001G014082F04AtanDown) := pow_two q11EdgeS001G014082F04AtanDown
  have hBridge8 : (q11EdgeS001G014082F04AtanDown ^ 2) = N3.frac (58000222550408072089) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G014082F04AtanDown ^ 2)) = N3.frac (-58000222550408072089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (58000222550408072089) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G014082F04AtanH4 = N3.frac (3324024001937276557793183) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_658d65f8759081d6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G014082F04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-58000222550408072089 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-58000222550408072089 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G014082F04AtanDown ^ 2)) * q11EdgeS001G014082F04AtanH5) = N3.frac (-58000222550408072089) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-58000222550408072089 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3324024001937276557793183 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G014082F04AtanDown ^ 2)) * q11EdgeS001G014082F04AtanH5)) = N3.frac (3324024001937276557793183) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3324024001937276557793183 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3324024001937276557793183 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G014082F04AtanDown ^ 2)) * q11EdgeS001G014082F04AtanH5)) = q11EdgeS001G014082F04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G014082F04AtanDown ^ 2) 4 1 q11EdgeS001G014082F04AtanH5 q11EdgeS001G014082F04AtanH4 q11EdgeS001G014082F04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_10fe75612636c2e1 : q11EdgeS001G014082F04AtanH3 = N3.frac (9041691822061834985594921087784447681817165224655) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G014082F04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G014082F04AtanH3_exact : hsum (-q11EdgeS001G014082F04AtanDown ^ 2) 3 3 = q11EdgeS001G014082F04AtanH3 := by
  have hBridge1 : q11EdgeS001G014082F04AtanDown = N3.frac (7615787717) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7615787717 : Int) * (7615787717 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (58000222550408072089 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G014082F04AtanDown * q11EdgeS001G014082F04AtanDown) = N3.frac (58000222550408072089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G014082F04AtanDown ^ 2) = (q11EdgeS001G014082F04AtanDown * q11EdgeS001G014082F04AtanDown) := pow_two q11EdgeS001G014082F04AtanDown
  have hBridge8 : (q11EdgeS001G014082F04AtanDown ^ 2) = N3.frac (58000222550408072089) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G014082F04AtanDown ^ 2)) = N3.frac (-58000222550408072089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (58000222550408072089) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G014082F04AtanH3 = N3.frac (9041691822061834985594921087784447681817165224655) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_10fe75612636c2e1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G014082F04AtanH4 = N3.frac (3324024001937276557793183) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_658d65f8759081d6
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-58000222550408072089 : Int) * (3324024001937276557793183 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-192794131875260112911259235364786043416769287 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G014082F04AtanDown ^ 2)) * q11EdgeS001G014082F04AtanH4) = N3.frac (-192794131875260112911259235364786043416769287) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-192794131875260112911259235364786043416769287 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9041691822061834985594921087784447681817165224655 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G014082F04AtanDown ^ 2)) * q11EdgeS001G014082F04AtanH4)) = N3.frac (9041691822061834985594921087784447681817165224655) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9041691822061834985594921087784447681817165224655 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9041691822061834985594921087784447681817165224655 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G014082F04AtanDown ^ 2)) * q11EdgeS001G014082F04AtanH4)) = q11EdgeS001G014082F04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G014082F04AtanDown ^ 2) 3 2 q11EdgeS001G014082F04AtanH4 q11EdgeS001G014082F04AtanH3 q11EdgeS001G014082F04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_873b02a5ce74d874 : q11EdgeS001G014082F04AtanH2 = N3.frac (19129018772613883863313664227949259898912822523239374825486019482770877037) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G014082F04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G014082F04AtanH2_exact : hsum (-q11EdgeS001G014082F04AtanDown ^ 2) 2 4 = q11EdgeS001G014082F04AtanH2 := by
  have hBridge1 : q11EdgeS001G014082F04AtanDown = N3.frac (7615787717) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7615787717 : Int) * (7615787717 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (58000222550408072089 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G014082F04AtanDown * q11EdgeS001G014082F04AtanDown) = N3.frac (58000222550408072089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G014082F04AtanDown ^ 2) = (q11EdgeS001G014082F04AtanDown * q11EdgeS001G014082F04AtanDown) := pow_two q11EdgeS001G014082F04AtanDown
  have hBridge8 : (q11EdgeS001G014082F04AtanDown ^ 2) = N3.frac (58000222550408072089) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G014082F04AtanDown ^ 2)) = N3.frac (-58000222550408072089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (58000222550408072089) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G014082F04AtanH2 = N3.frac (19129018772613883863313664227949259898912822523239374825486019482770877037) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_873b02a5ce74d874
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G014082F04AtanH3 = N3.frac (9041691822061834985594921087784447681817165224655) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_10fe75612636c2e1
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-58000222550408072089 : Int) * (9041691822061834985594921087784447681817165224655 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-524420137911791091095804456530931056330309523387341084899533120154295 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G014082F04AtanDown ^ 2)) * q11EdgeS001G014082F04AtanH3) = N3.frac (-524420137911791091095804456530931056330309523387341084899533120154295) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-524420137911791091095804456530931056330309523387341084899533120154295 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19129018772613883863313664227949259898912822523239374825486019482770877037 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G014082F04AtanDown ^ 2)) * q11EdgeS001G014082F04AtanH3)) = N3.frac (19129018772613883863313664227949259898912822523239374825486019482770877037) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19129018772613883863313664227949259898912822523239374825486019482770877037 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19129018772613883863313664227949259898912822523239374825486019482770877037 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G014082F04AtanDown ^ 2)) * q11EdgeS001G014082F04AtanH3)) = q11EdgeS001G014082F04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G014082F04AtanDown ^ 2) 2 3 q11EdgeS001G014082F04AtanH3 q11EdgeS001G014082F04AtanH2 q11EdgeS001G014082F04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_195ca8ef29d779a9 : q11EdgeS001G014082F04AtanH1 = N3.frac (9635863272375310996677721231312903417753502316190234999838387127957008966575159042953260127450587) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G014082F04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G014082F04AtanH1_exact : hsum (-q11EdgeS001G014082F04AtanDown ^ 2) 1 5 = q11EdgeS001G014082F04AtanH1 := by
  have hBridge1 : q11EdgeS001G014082F04AtanDown = N3.frac (7615787717) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7615787717 : Int) * (7615787717 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (58000222550408072089 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G014082F04AtanDown * q11EdgeS001G014082F04AtanDown) = N3.frac (58000222550408072089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G014082F04AtanDown ^ 2) = (q11EdgeS001G014082F04AtanDown * q11EdgeS001G014082F04AtanDown) := pow_two q11EdgeS001G014082F04AtanDown
  have hBridge8 : (q11EdgeS001G014082F04AtanDown ^ 2) = N3.frac (58000222550408072089) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G014082F04AtanDown ^ 2)) = N3.frac (-58000222550408072089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (58000222550408072089) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G014082F04AtanH1 = N3.frac (9635863272375310996677721231312903417753502316190234999838387127957008966575159042953260127450587) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_195ca8ef29d779a9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G014082F04AtanH2 = N3.frac (19129018772613883863313664227949259898912822523239374825486019482770877037) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_873b02a5ce74d874
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-58000222550408072089 : Int) * (19129018772613883863313664227949259898912822523239374825486019482770877037 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-1109487345982539127943107069255536801668478036069489571117001084646436849215313595650850720293 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G014082F04AtanDown ^ 2)) * q11EdgeS001G014082F04AtanH2) = N3.frac (-1109487345982539127943107069255536801668478036069489571117001084646436849215313595650850720293) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-1109487345982539127943107069255536801668478036069489571117001084646436849215313595650850720293 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9635863272375310996677721231312903417753502316190234999838387127957008966575159042953260127450587 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G014082F04AtanDown ^ 2)) * q11EdgeS001G014082F04AtanH2)) = N3.frac (9635863272375310996677721231312903417753502316190234999838387127957008966575159042953260127450587) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9635863272375310996677721231312903417753502316190234999838387127957008966575159042953260127450587 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9635863272375310996677721231312903417753502316190234999838387127957008966575159042953260127450587 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G014082F04AtanDown ^ 2)) * q11EdgeS001G014082F04AtanH2)) = q11EdgeS001G014082F04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G014082F04AtanDown ^ 2) 1 4 q11EdgeS001G014082F04AtanH2 q11EdgeS001G014082F04AtanH1 q11EdgeS001G014082F04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_fe1d83270a8646f4 : q11EdgeS001G014082F04AtanH0 = N3.frac (8737230011898176638683212285896654350037804000354326141074708885570358913235030024324483568530312551917560117113158149917) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G014082F04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G014082F04AtanH0_exact : hsum (-q11EdgeS001G014082F04AtanDown ^ 2) 0 6 = q11EdgeS001G014082F04AtanH0 := by
  have hBridge1 : q11EdgeS001G014082F04AtanDown = N3.frac (7615787717) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7615787717 : Int) * (7615787717 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (58000222550408072089 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G014082F04AtanDown * q11EdgeS001G014082F04AtanDown) = N3.frac (58000222550408072089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G014082F04AtanDown ^ 2) = (q11EdgeS001G014082F04AtanDown * q11EdgeS001G014082F04AtanDown) := pow_two q11EdgeS001G014082F04AtanDown
  have hBridge8 : (q11EdgeS001G014082F04AtanDown ^ 2) = N3.frac (58000222550408072089) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G014082F04AtanDown ^ 2)) = N3.frac (-58000222550408072089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (58000222550408072089) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G014082F04AtanH0 = N3.frac (8737230011898176638683212285896654350037804000354326141074708885570358913235030024324483568530312551917560117113158149917) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_fe1d83270a8646f4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G014082F04AtanH1 = N3.frac (9635863272375310996677721231312903417753502316190234999838387127957008966575159042953260127450587) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_195ca8ef29d779a9
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-58000222550408072089 : Int) * (9635863272375310996677721231312903417753502316190234999838387127957008966575159042953260127450587 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-558882214263071431787646711193447376678980264091312009504659755172346812191400862744116152966340587717706017281366243 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G014082F04AtanDown ^ 2)) * q11EdgeS001G014082F04AtanH1) = N3.frac (-558882214263071431787646711193447376678980264091312009504659755172346812191400862744116152966340587717706017281366243) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-558882214263071431787646711193447376678980264091312009504659755172346812191400862744116152966340587717706017281366243 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8737230011898176638683212285896654350037804000354326141074708885570358913235030024324483568530312551917560117113158149917 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G014082F04AtanDown ^ 2)) * q11EdgeS001G014082F04AtanH1)) = N3.frac (8737230011898176638683212285896654350037804000354326141074708885570358913235030024324483568530312551917560117113158149917) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8737230011898176638683212285896654350037804000354326141074708885570358913235030024324483568530312551917560117113158149917 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8737230011898176638683212285896654350037804000354326141074708885570358913235030024324483568530312551917560117113158149917 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G014082F04AtanDown ^ 2)) * q11EdgeS001G014082F04AtanH1)) = q11EdgeS001G014082F04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G014082F04AtanDown ^ 2) 0 5 q11EdgeS001G014082F04AtanH1 q11EdgeS001G014082F04AtanH0 q11EdgeS001G014082F04AtanH1_exact hBridge33
theorem q11EdgeS001G014082F04AtanP0_exact : (q11EdgeS001G014082F04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G014082F04AtanP0 := by
  have hBridge1 : q11EdgeS001G014082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G014082F04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_b0286fbf060164f8 : q11EdgeS001G014082F04AtanP1 = N3.frac (58000222550408072089) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G014082F04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G014082F04AtanP1_exact : (q11EdgeS001G014082F04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G014082F04AtanP1 := by
  have hBridge1 : q11EdgeS001G014082F04AtanP1 = N3.frac (58000222550408072089) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_b0286fbf060164f8
  have hBridge2 : q11EdgeS001G014082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G014082F04AtanDown = N3.frac (7615787717) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (7615787717 : Int) * (7615787717 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (58000222550408072089 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G014082F04AtanDown * q11EdgeS001G014082F04AtanDown) = N3.frac (58000222550408072089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G014082F04AtanDown ^ 2) = (q11EdgeS001G014082F04AtanDown * q11EdgeS001G014082F04AtanDown) := pow_two q11EdgeS001G014082F04AtanDown
  have hBridge10 : (q11EdgeS001G014082F04AtanDown ^ 2) = N3.frac (58000222550408072089) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (58000222550408072089 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (58000222550408072089 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G014082F04AtanP0 * (q11EdgeS001G014082F04AtanDown ^ 2)) = N3.frac (58000222550408072089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (58000222550408072089 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (58000222550408072089 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G014082F04AtanP0 * (q11EdgeS001G014082F04AtanDown ^ 2)) = q11EdgeS001G014082F04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G014082F04AtanDown ^ 2) 0 q11EdgeS001G014082F04AtanP0 q11EdgeS001G014082F04AtanP1 q11EdgeS001G014082F04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_d3de5cb0fe8eafd3 : q11EdgeS001G014082F04AtanP2 = N3.frac (3364025815896865046457053336729820823921) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G014082F04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G014082F04AtanP2_exact : (q11EdgeS001G014082F04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G014082F04AtanP2 := by
  have hBridge1 : q11EdgeS001G014082F04AtanP2 = N3.frac (3364025815896865046457053336729820823921) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_d3de5cb0fe8eafd3
  have hBridge2 : q11EdgeS001G014082F04AtanP1 = N3.frac (58000222550408072089) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_b0286fbf060164f8
  have hBridge3 : q11EdgeS001G014082F04AtanDown = N3.frac (7615787717) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (7615787717 : Int) * (7615787717 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (58000222550408072089 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G014082F04AtanDown * q11EdgeS001G014082F04AtanDown) = N3.frac (58000222550408072089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G014082F04AtanDown ^ 2) = (q11EdgeS001G014082F04AtanDown * q11EdgeS001G014082F04AtanDown) := pow_two q11EdgeS001G014082F04AtanDown
  have hBridge10 : (q11EdgeS001G014082F04AtanDown ^ 2) = N3.frac (58000222550408072089) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (58000222550408072089 : Int) * (58000222550408072089 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (3364025815896865046457053336729820823921 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G014082F04AtanP1 * (q11EdgeS001G014082F04AtanDown ^ 2)) = N3.frac (3364025815896865046457053336729820823921) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3364025815896865046457053336729820823921 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (3364025815896865046457053336729820823921 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G014082F04AtanP1 * (q11EdgeS001G014082F04AtanDown ^ 2)) = q11EdgeS001G014082F04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G014082F04AtanDown ^ 2) 1 q11EdgeS001G014082F04AtanP1 q11EdgeS001G014082F04AtanP2 q11EdgeS001G014082F04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_1e34fb757fccc516 : q11EdgeS001G014082F04AtanP3 = N3.frac (195114245987336265583968145675608508812946122030763143640969) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G014082F04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G014082F04AtanP3_exact : (q11EdgeS001G014082F04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G014082F04AtanP3 := by
  have hBridge1 : q11EdgeS001G014082F04AtanP3 = N3.frac (195114245987336265583968145675608508812946122030763143640969) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_1e34fb757fccc516
  have hBridge2 : q11EdgeS001G014082F04AtanP2 = N3.frac (3364025815896865046457053336729820823921) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_d3de5cb0fe8eafd3
  have hBridge3 : q11EdgeS001G014082F04AtanDown = N3.frac (7615787717) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (7615787717 : Int) * (7615787717 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (58000222550408072089 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G014082F04AtanDown * q11EdgeS001G014082F04AtanDown) = N3.frac (58000222550408072089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G014082F04AtanDown ^ 2) = (q11EdgeS001G014082F04AtanDown * q11EdgeS001G014082F04AtanDown) := pow_two q11EdgeS001G014082F04AtanDown
  have hBridge10 : (q11EdgeS001G014082F04AtanDown ^ 2) = N3.frac (58000222550408072089) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3364025815896865046457053336729820823921 : Int) * (58000222550408072089 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (195114245987336265583968145675608508812946122030763143640969 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G014082F04AtanP2 * (q11EdgeS001G014082F04AtanDown ^ 2)) = N3.frac (195114245987336265583968145675608508812946122030763143640969) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (195114245987336265583968145675608508812946122030763143640969 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (195114245987336265583968145675608508812946122030763143640969 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G014082F04AtanP2 * (q11EdgeS001G014082F04AtanDown ^ 2)) = q11EdgeS001G014082F04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G014082F04AtanDown ^ 2) 2 q11EdgeS001G014082F04AtanP2 q11EdgeS001G014082F04AtanP3 q11EdgeS001G014082F04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_f02e9d2045df5b59 : q11EdgeS001G014082F04AtanP4 = N3.frac (11316669690020568563509770338738422303939813279481194111775361735940727285814241) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G014082F04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G014082F04AtanP4_exact : (q11EdgeS001G014082F04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G014082F04AtanP4 := by
  have hBridge1 : q11EdgeS001G014082F04AtanP4 = N3.frac (11316669690020568563509770338738422303939813279481194111775361735940727285814241) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_f02e9d2045df5b59
  have hBridge2 : q11EdgeS001G014082F04AtanP3 = N3.frac (195114245987336265583968145675608508812946122030763143640969) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_1e34fb757fccc516
  have hBridge3 : q11EdgeS001G014082F04AtanDown = N3.frac (7615787717) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (7615787717 : Int) * (7615787717 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (58000222550408072089 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G014082F04AtanDown * q11EdgeS001G014082F04AtanDown) = N3.frac (58000222550408072089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G014082F04AtanDown ^ 2) = (q11EdgeS001G014082F04AtanDown * q11EdgeS001G014082F04AtanDown) := pow_two q11EdgeS001G014082F04AtanDown
  have hBridge10 : (q11EdgeS001G014082F04AtanDown ^ 2) = N3.frac (58000222550408072089) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (195114245987336265583968145675608508812946122030763143640969 : Int) * (58000222550408072089 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (11316669690020568563509770338738422303939813279481194111775361735940727285814241 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G014082F04AtanP3 * (q11EdgeS001G014082F04AtanDown ^ 2)) = N3.frac (11316669690020568563509770338738422303939813279481194111775361735940727285814241) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11316669690020568563509770338738422303939813279481194111775361735940727285814241 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (11316669690020568563509770338738422303939813279481194111775361735940727285814241 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G014082F04AtanP3 * (q11EdgeS001G014082F04AtanDown ^ 2)) = q11EdgeS001G014082F04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G014082F04AtanDown ^ 2) 3 q11EdgeS001G014082F04AtanP3 q11EdgeS001G014082F04AtanP4 q11EdgeS001G014082F04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_765474cd060963f0 : q11EdgeS001G014082F04AtanP5 = N3.frac (656369360550650507802030164612896541018432137629487519557948388008723187548399434923036067390819449) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G014082F04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G014082F04AtanP5_exact : (q11EdgeS001G014082F04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G014082F04AtanP5 := by
  have hBridge1 : q11EdgeS001G014082F04AtanP5 = N3.frac (656369360550650507802030164612896541018432137629487519557948388008723187548399434923036067390819449) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_765474cd060963f0
  have hBridge2 : q11EdgeS001G014082F04AtanP4 = N3.frac (11316669690020568563509770338738422303939813279481194111775361735940727285814241) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_f02e9d2045df5b59
  have hBridge3 : q11EdgeS001G014082F04AtanDown = N3.frac (7615787717) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (7615787717 : Int) * (7615787717 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (58000222550408072089 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G014082F04AtanDown * q11EdgeS001G014082F04AtanDown) = N3.frac (58000222550408072089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G014082F04AtanDown ^ 2) = (q11EdgeS001G014082F04AtanDown * q11EdgeS001G014082F04AtanDown) := pow_two q11EdgeS001G014082F04AtanDown
  have hBridge10 : (q11EdgeS001G014082F04AtanDown ^ 2) = N3.frac (58000222550408072089) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (11316669690020568563509770338738422303939813279481194111775361735940727285814241 : Int) * (58000222550408072089 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (656369360550650507802030164612896541018432137629487519557948388008723187548399434923036067390819449 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G014082F04AtanP4 * (q11EdgeS001G014082F04AtanDown ^ 2)) = N3.frac (656369360550650507802030164612896541018432137629487519557948388008723187548399434923036067390819449) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (656369360550650507802030164612896541018432137629487519557948388008723187548399434923036067390819449 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (656369360550650507802030164612896541018432137629487519557948388008723187548399434923036067390819449 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G014082F04AtanP4 * (q11EdgeS001G014082F04AtanDown ^ 2)) = q11EdgeS001G014082F04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G014082F04AtanDown ^ 2) 4 q11EdgeS001G014082F04AtanP4 q11EdgeS001G014082F04AtanP5 q11EdgeS001G014082F04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_bb59355bdb9ee99d : q11EdgeS001G014082F04AtanP6 = N3.frac (38069568987206766015903759032388819226908866202416771366715684606025136574401458343195948176359788751110891421975258961) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS001G014082F04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G014082F04AtanP6_exact : (q11EdgeS001G014082F04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G014082F04AtanP6 := by
  have hBridge1 : q11EdgeS001G014082F04AtanP6 = N3.frac (38069568987206766015903759032388819226908866202416771366715684606025136574401458343195948176359788751110891421975258961) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_bb59355bdb9ee99d
  have hBridge2 : q11EdgeS001G014082F04AtanP5 = N3.frac (656369360550650507802030164612896541018432137629487519557948388008723187548399434923036067390819449) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_765474cd060963f0
  have hBridge3 : q11EdgeS001G014082F04AtanDown = N3.frac (7615787717) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (7615787717 : Int) * (7615787717 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (58000222550408072089 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G014082F04AtanDown * q11EdgeS001G014082F04AtanDown) = N3.frac (58000222550408072089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G014082F04AtanDown ^ 2) = (q11EdgeS001G014082F04AtanDown * q11EdgeS001G014082F04AtanDown) := pow_two q11EdgeS001G014082F04AtanDown
  have hBridge10 : (q11EdgeS001G014082F04AtanDown ^ 2) = N3.frac (58000222550408072089) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (656369360550650507802030164612896541018432137629487519557948388008723187548399434923036067390819449 : Int) * (58000222550408072089 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (38069568987206766015903759032388819226908866202416771366715684606025136574401458343195948176359788751110891421975258961 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G014082F04AtanP5 * (q11EdgeS001G014082F04AtanDown ^ 2)) = N3.frac (38069568987206766015903759032388819226908866202416771366715684606025136574401458343195948176359788751110891421975258961) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (38069568987206766015903759032388819226908866202416771366715684606025136574401458343195948176359788751110891421975258961 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (38069568987206766015903759032388819226908866202416771366715684606025136574401458343195948176359788751110891421975258961 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G014082F04AtanP5 * (q11EdgeS001G014082F04AtanDown ^ 2)) = q11EdgeS001G014082F04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G014082F04AtanDown ^ 2) 5 q11EdgeS001G014082F04AtanP5 q11EdgeS001G014082F04AtanP6 q11EdgeS001G014082F04AtanP5_exact hBridge19
def q11EdgeS001G014082F04AtanSeries : QI := ⟨((261439746030187119530296775990428677614383563339038432205289139037276068197326204215007190503361849152963934597265931312758703452285666313627630719037200003 : Rat) / (45045 * 2 ^ 507)), ((261439746047352544756004824029635984691751517238542965221209878440313536135232530323545185963828723315619301246437546129998810847231954643880947424308898173 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS001G014082F04AtanShifted : QI := ⟨((261439746030187119530296775990428677614383563339038432205289139037276068197326204215007190503361849152963934597265931312758703452285666313627630719037200003 : Rat) / (45045 * 2 ^ 507)), ((261439746047352544756004824029635984691751517238542965221209878440313536135232530323545185963828723315619301246437546129998810847231954643880947424308898173 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS001G014082F04AtanPositive : QI := ⟨((560476640060083075058162594216119271091040086452375851228240041727078178810523711872395905057755033237215557785621918005277530382942678975624311079183926207173551507132471 : Rat) / (859165191650390625 * 2 ^ 507)), ((560476640060410479563321513954814865913343938477053280874833972345745853335612255503017010584684086657672905340530987840614436614523849860812677762205122934721307653681097 : Rat) / (859165191650390625 * 2 ^ 507))⟩
def q11EdgeS001G014082F04AtanValue : QI := ⟨((855939112489 : Rat) / 549755813888), ((427969556245 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_6103fb168ab94884 : q11EdgeS001G014082F04AtanSeries.lo = N3.frac (261439746030187119530296775990428677614383563339038432205289139037276068197326204215007190503361849152963934597265931312758703452285666313627630719037200003) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G014082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e7fd0aff31e5f895 : q11EdgeS001G014082F04AtanSeries.hi = N3.frac (261439746047352544756004824029635984691751517238542965221209878440313536135232530323545185963828723315619301246437546129998810847231954643880947424308898173) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G014082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G014082F04AtanSeries_exact : atser q11EdgeS001G014082F04AtanRatio = q11EdgeS001G014082F04AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G014082F04AtanRatio q11EdgeS001G014082F04AtanDown q11EdgeS001G014082F04AtanUp q11EdgeS001G014082F04AtanH0 q11EdgeS001G014082F04AtanP6 q11EdgeS001G014082F04AtanSeries
    q11EdgeS001G014082F04AtanDown_exact q11EdgeS001G014082F04AtanUp_exact q11EdgeS001G014082F04AtanH0_exact q11EdgeS001G014082F04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G014082F04AtanDown = N3.frac (7615787717) (549755813888) := rfl
  have hBridge5 : q11EdgeS001G014082F04AtanUp = N3.frac (15231575435) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G014082F04AtanH0 = N3.frac (8737230011898176638683212285896654350037804000354326141074708885570358913235030024324483568530312551917560117113158149917) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_fe1d83270a8646f4
  have hBridge7 : q11EdgeS001G014082F04AtanP6 = N3.frac (38069568987206766015903759032388819226908866202416771366715684606025136574401458343195948176359788751110891421975258961) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_bb59355bdb9ee99d
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (7615787717 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7615787717 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G014082F04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (7615787717 : Int) * (8737230011898176638683212285896654350037804000354326141074708885570358913235030024324483568530312551917560117113158149917 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (66540889005217897499579955181035232530412526191551940673008777110077497950696810393376613183581482075064679136519471337216333169489 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G014082F04AtanDown * q11EdgeS001G014082F04AtanH0) = N3.frac (66540889005217897499579955181035232530412526191551940673008777110077497950696810393376613183581482075064679136519471337216333169489) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (7615787717 : Int) * (38069568987206766015903759032388819226908866202416771366715684606025136574401458343195948176359788751110891421975258961 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (289929755884253418763212874692994574636425979102762083089430613453812219316574083076998872645689428943425096996399841073077982037 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G014082F04AtanDown * q11EdgeS001G014082F04AtanP6) = N3.frac (289929755884253418763212874692994574636425979102762083089430613453812219316574083076998872645689428943425096996399841073077982037) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (289929755884253418763212874692994574636425979102762083089430613453812219316574083076998872645689428943425096996399841073077982037 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (289929755884253418763212874692994574636425979102762083089430613453812219316574083076998872645689428943425096996399841073077982037 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G014082F04AtanDown * q11EdgeS001G014082F04AtanP6) / (13 : Rat)) = N3.frac (289929755884253418763212874692994574636425979102762083089430613453812219316574083076998872645689428943425096996399841073077982037) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((66540889005217897499579955181035232530412526191551940673008777110077497950696810393376613183581482075064679136519471337216333169489 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (289929755884253418763212874692994574636425979102762083089430613453812219316574083076998872645689428943425096996399841073077982037 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (261439746030187119530296775990428677614383563339038432205289139037276068197326204215007190503361849152963934597265931312758703452285666313627630719037200003 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G014082F04AtanDown * q11EdgeS001G014082F04AtanH0) - ((q11EdgeS001G014082F04AtanDown * q11EdgeS001G014082F04AtanP6) / (13 : Rat))) = N3.frac (261439746030187119530296775990428677614383563339038432205289139037276068197326204215007190503361849152963934597265931312758703452285666313627630719037200003) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((66540889005217897499579955181035232530412526191551940673008777110077497950696810393376613183581482075064679136519471337216333169489 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (289929755884253418763212874692994574636425979102762083089430613453812219316574083076998872645689428943425096996399841073077982037 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (261439746030187119530298785203636955490575592404260054657691369469311250338562013969158425422041713011359658199453365940501281388207851364526267149452716413 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G014082F04AtanDown * q11EdgeS001G014082F04AtanH0) + ((q11EdgeS001G014082F04AtanDown * q11EdgeS001G014082F04AtanP6) / (13 : Rat))) = N3.frac (261439746030187119530298785203636955490575592404260054657691369469311250338562013969158425422041713011359658199453365940501281388207851364526267149452716413) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((15231575435 : Int) * 549755813888 - (7615787717 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS001G014082F04AtanUp - q11EdgeS001G014082F04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((261439746030187119530298785203636955490575592404260054657691369469311250338562013969158425422041713011359658199453365940501281388207851364526267149452716413 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (261439746047352544756004824029635984691751517238542965221209878440313536135232530323545185963828723315619301246437546129998810847231954643880947424308898173 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G014082F04AtanDown * q11EdgeS001G014082F04AtanH0) + ((q11EdgeS001G014082F04AtanDown * q11EdgeS001G014082F04AtanP6) / (13 : Rat))) + (q11EdgeS001G014082F04AtanUp - q11EdgeS001G014082F04AtanDown)) = N3.frac (261439746047352544756004824029635984691751517238542965221209878440313536135232530323545185963828723315619301246437546129998810847231954643880947424308898173) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G014082F04AtanSeries.lo = N3.frac (261439746030187119530296775990428677614383563339038432205289139037276068197326204215007190503361849152963934597265931312758703452285666313627630719037200003) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6103fb168ab94884
  have hBridge52 : q11EdgeS001G014082F04AtanSeries.hi = N3.frac (261439746047352544756004824029635984691751517238542965221209878440313536135232530323545185963828723315619301246437546129998810847231954643880947424308898173) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e7fd0aff31e5f895
  have hInt53 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (261439746030187119530296775990428677614383563339038432205289139037276068197326204215007190503361849152963934597265931312758703452285666313627630719037200003 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (261439746030187119530296775990428677614383563339038432205289139037276068197326204215007190503361849152963934597265931312758703452285666313627630719037200003 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G014082F04AtanDown * q11EdgeS001G014082F04AtanH0) - ((q11EdgeS001G014082F04AtanDown * q11EdgeS001G014082F04AtanP6) / (13 : Rat))) = q11EdgeS001G014082F04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (261439746047352544756004824029635984691751517238542965221209878440313536135232530323545185963828723315619301246437546129998810847231954643880947424308898173 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (261439746047352544756004824029635984691751517238542965221209878440313536135232530323545185963828723315619301246437546129998810847231954643880947424308898173 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G014082F04AtanDown * q11EdgeS001G014082F04AtanH0) + ((q11EdgeS001G014082F04AtanDown * q11EdgeS001G014082F04AtanP6) / (13 : Rat))) + (q11EdgeS001G014082F04AtanUp - q11EdgeS001G014082F04AtanDown)) = q11EdgeS001G014082F04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_c0b703b47d0122ad : q11EdgeS001G014082F04AtanShifted.lo = N3.frac (261439746030187119530296775990428677614383563339038432205289139037276068197326204215007190503361849152963934597265931312758703452285666313627630719037200003) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G014082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_12b61cf86a56b32a : q11EdgeS001G014082F04AtanShifted.hi = N3.frac (261439746047352544756004824029635984691751517238542965221209878440313536135232530323545185963828723315619301246437546129998810847231954643880947424308898173) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G014082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G014082F04AtanShifted_exact : atanS q11EdgeS001G014082F04AtanReduced = q11EdgeS001G014082F04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G014082F04AtanReduced q11EdgeS001G014082F04AtanRatio q11EdgeS001G014082F04AtanIndex q11EdgeS001G014082F04AtanSeries q11EdgeS001G014082F04AtanShifted
    q11EdgeS001G014082F04AtanIndex_exact q11EdgeS001G014082F04AtanRatio_exact q11EdgeS001G014082F04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G014082F04AtanSeries.lo = N3.frac (261439746030187119530296775990428677614383563339038432205289139037276068197326204215007190503361849152963934597265931312758703452285666313627630719037200003) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6103fb168ab94884
  have hBridge5 : q11EdgeS001G014082F04AtanSeries.hi = N3.frac (261439746047352544756004824029635984691751517238542965221209878440313536135232530323545185963828723315619301246437546129998810847231954643880947424308898173) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e7fd0aff31e5f895
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (261439746030187119530296775990428677614383563339038432205289139037276068197326204215007190503361849152963934597265931312758703452285666313627630719037200003 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (261439746030187119530296775990428677614383563339038432205289139037276068197326204215007190503361849152963934597265931312758703452285666313627630719037200003 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G014082F04AtanSeries.lo) = N3.frac (261439746030187119530296775990428677614383563339038432205289139037276068197326204215007190503361849152963934597265931312758703452285666313627630719037200003) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (261439746047352544756004824029635984691751517238542965221209878440313536135232530323545185963828723315619301246437546129998810847231954643880947424308898173 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (261439746047352544756004824029635984691751517238542965221209878440313536135232530323545185963828723315619301246437546129998810847231954643880947424308898173 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G014082F04AtanSeries.hi) = N3.frac (261439746047352544756004824029635984691751517238542965221209878440313536135232530323545185963828723315619301246437546129998810847231954643880947424308898173) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G014082F04AtanShifted.lo = N3.frac (261439746030187119530296775990428677614383563339038432205289139037276068197326204215007190503361849152963934597265931312758703452285666313627630719037200003) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c0b703b47d0122ad
  have hBridge17 : q11EdgeS001G014082F04AtanShifted.hi = N3.frac (261439746047352544756004824029635984691751517238542965221209878440313536135232530323545185963828723315619301246437546129998810847231954643880947424308898173) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_12b61cf86a56b32a
  have hInt18 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (261439746030187119530296775990428677614383563339038432205289139037276068197326204215007190503361849152963934597265931312758703452285666313627630719037200003 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (261439746030187119530296775990428677614383563339038432205289139037276068197326204215007190503361849152963934597265931312758703452285666313627630719037200003 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G014082F04AtanSeries.lo) = q11EdgeS001G014082F04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (261439746047352544756004824029635984691751517238542965221209878440313536135232530323545185963828723315619301246437546129998810847231954643880947424308898173 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (261439746047352544756004824029635984691751517238542965221209878440313536135232530323545185963828723315619301246437546129998810847231954643880947424308898173 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G014082F04AtanSeries.hi) = q11EdgeS001G014082F04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G014082F04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_4219d47521efbfd9 : q11EdgeS001G014082F04AtanPositive.lo = N3.frac (560476640060083075058162594216119271091040086452375851228240041727078178810523711872395905057755033237215557785621918005277530382942678975624311079183926207173551507132471) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G014082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_33673a8c95b5cb0e : q11EdgeS001G014082F04AtanPositive.hi = N3.frac (560476640060410479563321513954814865913343938477053280874833972345745853335612255503017010584684086657672905340530987840614436614523849860812677762205122934721307653681097) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G014082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G014082F04AtanPositive_exact : atanP q11EdgeS001G014082F04AtanMagnitude = q11EdgeS001G014082F04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G014082F04AtanMagnitude q11EdgeS001G014082F04AtanReduced q11EdgeS001G014082F04AtanShifted q11EdgeS001G014082F04AtanPositive
    q11EdgeS001G014082F04AtanReduced_exact q11EdgeS001G014082F04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G014082F04AtanMagnitude = N3.frac (86425117025822370461) (1197250357500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1197250357500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1197250357499999999 rfl
  have hInt7 : (1 : Int) * 1197250357500000000 < (86425117025822370461 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 85227866668322370460 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G014082F04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G014082F04AtanShifted.lo = N3.frac (261439746030187119530296775990428677614383563339038432205289139037276068197326204215007190503361849152963934597265931312758703452285666313627630719037200003) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c0b703b47d0122ad
  have hBridge24 : q11EdgeS001G014082F04AtanShifted.hi = N3.frac (261439746047352544756004824029635984691751517238542965221209878440313536135232530323545185963828723315619301246437546129998810847231954643880947424308898173) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_12b61cf86a56b32a
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (261439746047352544756004824029635984691751517238542965221209878440313536135232530323545185963828723315619301246437546129998810847231954643880947424308898173 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (560476640060083075058162594216119271091040086452375851228240041727078178810523711872395905057755033237215557785621918005277530382942678975624311079183926207173551507132471 : Int) * 100000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G014082F04AtanShifted.hi) = N3.frac (560476640060083075058162594216119271091040086452375851228240041727078178810523711872395905057755033237215557785621918005277530382942678975624311079183926207173551507132471) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (261439746030187119530296775990428677614383563339038432205289139037276068197326204215007190503361849152963934597265931312758703452285666313627630719037200003 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (560476640060410479563321513954814865913343938477053280874833972345745853335612255503017010584684086657672905340530987840614436614523849860812677762205122934721307653681097 : Int) * 200000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G014082F04AtanShifted.lo) = N3.frac (560476640060410479563321513954814865913343938477053280874833972345745853335612255503017010584684086657672905340530987840614436614523849860812677762205122934721307653681097) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G014082F04AtanPositive.lo = N3.frac (560476640060083075058162594216119271091040086452375851228240041727078178810523711872395905057755033237215557785621918005277530382942678975624311079183926207173551507132471) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_4219d47521efbfd9
  have hBridge46 : q11EdgeS001G014082F04AtanPositive.hi = N3.frac (560476640060410479563321513954814865913343938477053280874833972345745853335612255503017010584684086657672905340530987840614436614523849860812677762205122934721307653681097) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_33673a8c95b5cb0e
  have hInt47 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (560476640060083075058162594216119271091040086452375851228240041727078178810523711872395905057755033237215557785621918005277530382942678975624311079183926207173551507132471 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (560476640060083075058162594216119271091040086452375851228240041727078178810523711872395905057755033237215557785621918005277530382942678975624311079183926207173551507132471 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G014082F04AtanShifted.hi) = q11EdgeS001G014082F04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (560476640060410479563321513954814865913343938477053280874833972345745853335612255503017010584684086657672905340530987840614436614523849860812677762205122934721307653681097 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (560476640060410479563321513954814865913343938477053280874833972345745853335612255503017010584684086657672905340530987840614436614523849860812677762205122934721307653681097 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G014082F04AtanShifted.lo) = q11EdgeS001G014082F04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G014082F04AtanValue_exact : atanI q11EdgeS001G014082F04AtanArgument = q11EdgeS001G014082F04AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G014082F04AtanArgument q11EdgeS001G014082F04AtanMagnitude q11EdgeS001G014082F04AtanPositive q11EdgeS001G014082F04AtanValue
    q11EdgeS001G014082F04AtanMagnitude_exact q11EdgeS001G014082F04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G014082F04AtanArgument = N3.frac (86425117025822370461) (1197250357500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1197250357500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1197250357499999999 rfl
  have hInt7 : (0 : Int) * 1197250357500000000 ≤ (86425117025822370461 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 86425117025822370461 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G014082F04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G014082F04AtanPositive.lo = N3.frac (560476640060083075058162594216119271091040086452375851228240041727078178810523711872395905057755033237215557785621918005277530382942678975624311079183926207173551507132471) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_4219d47521efbfd9
  have hBridge10 : q11EdgeS001G014082F04AtanPositive.hi = N3.frac (560476640060410479563321513954814865913343938477053280874833972345745853335612255503017010584684086657672905340530987840614436614523849860812677762205122934721307653681097) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_33673a8c95b5cb0e
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1711878224978 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) ≤ (560476640060083075058162594216119271091040086452375851228240041727078178810523711872395905057755033237215557785621918005277530382942678975624311079183926207173551507132471 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 164516611335146190727388899482423738000624464095382685942331729077513120122795590651921246478279842196818633627230880900289611897551667466930310100511825742201263275114496 rfl
  have hInt13 : (560476640060083075058162594216119271091040086452375851228240041727078178810523711872395905057755033237215557785621918005277530382942678975624311079183926207173551507132471 : Int) * 1099511627776 < ((1711878224978 : Int)+1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 195468447094252516632826261390621193180036280445656995313222127553078547013553445785375875857707347155871040900420348100223550507500597010821602802963374257798736724885503 rfl
  have hBridge14 : (rdn q11EdgeS001G014082F04AtanPositive.lo) = N3.frac (1711878224978) 1099511627776 := root129_rdn_cert (1711878224978 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1711878224980 : Int)-1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) < (560476640060410479563321513954814865913343938477053280874833972345745853335612255503017010584684086657672905340530987840614436614523849860812677762205122934721307653681097 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 164516613314227114826103776641244616948077711608556073300079421919593810819855170029057852936211401321573873416921707953467667737979263016580232614594367210190240871350271 rfl
  have hInt17 : (560476640060410479563321513954814865913343938477053280874833972345745853335612255503017010584684086657672905340530987840614436614523849860812677762205122934721307653681097 : Int) * 1099511627776 ≤ (1711878224980 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 195468445115171592534111384231800314232583032932483607955474434710997856316493866408239269399775788031115801110729521047045494667073001461171680288880832789809759128649728 rfl
  have hBridge18 : (rup q11EdgeS001G014082F04AtanPositive.hi) = N3.frac (1711878224980) 1099511627776 := root129_rup_cert (1711878224980 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G014082F04AtanValue.lo = N3.frac (855939112489) (549755813888) := rfl
  have hBridge20 : q11EdgeS001G014082F04AtanValue.hi = N3.frac (427969556245) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1711878224978 : Int) * 549755813888 = (855939112489 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G014082F04AtanPositive.lo) = q11EdgeS001G014082F04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1711878224980 : Int) * 274877906944 = (427969556245 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G014082F04AtanPositive.hi) = q11EdgeS001G014082F04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G014082F04 : EV := ⟨⟨((7235624577453 : Rat) / 1099511627776), ((7235624577685 : Rat) / 1099511627776)⟩, ⟨((4248288209235 : Rat) / 2199023255552), ((2124144104651 : Rat) / 1099511627776)⟩, ⟨((855939112489 : Rat) / 549755813888), ((427969556245 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS001G014082F04AtU_exact : edge q11EdgeS001G014082F04U q11EdgeS001G014082Y = q11EdgeS001G014082F04 := by
  refine q11Edge082_exact q11EdgeS001G014082F04U q11EdgeS001G014082Y q11EdgeS001G014082F04LogArgument q11EdgeS001G014082F04AtanArgument q11EdgeS001G014082F04LogValue q11EdgeS001G014082F04AtanValue q11EdgeS001G014082F04
    q11EdgeS001G014082F04LogArgument_exact q11EdgeS001G014082F04AtanArgument_exact q11EdgeS001G014082F04LogValue_exact q11EdgeS001G014082F04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G014082F04U = N3.frac (86425117025822370461) (12521866988326445000) := rfl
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
  have hInt18 : (0 : Int) * 12521866988326445000 ≤ (86425117025822370461 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 86425117025822370461 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G014082F04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (2504373397665289 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2504373397665288 rfl
  have hInt22 : (0 : Int) * 2504373397665289 ≤ (239450071500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 239450071500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G014082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G014082F04LogValue.lo = N3.frac (4248288209235) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G014082F04LogValue.hi = N3.frac (2124144104651) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (4248288209235 : Int) * (2199023255552 : Int) = (4248288209235 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G014082F04LogValue.lo) = N3.frac (4248288209235) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (2124144104651 : Int) * (1099511627776 : Int) = (2124144104651 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G014082F04LogValue.hi) = N3.frac (2124144104651) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G014082F04AtanValue.lo = N3.frac (855939112489) (549755813888) := rfl
  have hBridge37 : q11EdgeS001G014082F04AtanValue.hi = N3.frac (427969556245) (274877906944) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((4248288209235 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (2049264953683 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G014082F04LogValue.lo) - (1 : Rat)) = N3.frac (2049264953683) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (12521866988326445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (27535876710258736664034672640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (86425117025822370461 : Int) * (2049264953683 : Int) * (27535876710258736664034672640000 : Int) = (177107963438969734717746432357863 : Int) * 12521866988326445000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G014082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G014082F04LogValue.lo) - (1 : Rat))) = N3.frac (177107963438969734717746432357863) (27535876710258736664034672640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (2504373397665289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (43024807359779276037554176 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (239450071500000 : Int) * (855939112489 : Int) * (43024807359779276037554176 : Int) = (6404833802660549780109375 : Int) * 2504373397665289 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS001G014082Y * q11EdgeS001G014082F04AtanValue.lo) = N3.frac (6404833802660549780109375) (43024807359779276037554176) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (27535876710258736664034672640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (43024807359779276037554176 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (27535876710258736664034672640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((177107963438969734717746432357863 : Int) * 43024807359779276037554176 + (6404833802660549780109375 : Int) * 27535876710258736664034672640000) * (27535876710258736664034672640000 : Int) = (181207057072672486577016432357863 : Int) * 27535876710258736664034672640000 * 43024807359779276037554176 := rfl
  have hBridge57 : ((q11EdgeS001G014082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G014082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS001G014082Y * q11EdgeS001G014082F04AtanValue.lo)) = N3.frac (181207057072672486577016432357863) (27535876710258736664034672640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((2124144104651 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1024632476875 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G014082F04LogValue.hi) - (1 : Rat)) = N3.frac (1024632476875) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (12521866988326445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (22028701368206989331227738112 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (86425117025822370461 : Int) * (1024632476875 : Int) * (22028701368206989331227738112 : Int) = (141686370755808174046781224943 : Int) * 12521866988326445000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS001G014082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G014082F04LogValue.hi) - (1 : Rat))) = N3.frac (141686370755808174046781224943) (22028701368206989331227738112) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (2504373397665289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (21512403679889638018777088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (239450071500000 : Int) * (427969556245 : Int) * (21512403679889638018777088 : Int) = (3202416901334016297421875 : Int) * 2504373397665289 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS001G014082Y * q11EdgeS001G014082F04AtanValue.hi) = N3.frac (3202416901334016297421875) (21512403679889638018777088) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (22028701368206989331227738112 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (21512403679889638018777088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (22028701368206989331227738112 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((141686370755808174046781224943 : Int) * 21512403679889638018777088 + (3202416901334016297421875 : Int) * 22028701368206989331227738112) * (22028701368206989331227738112 : Int) = (144965645662774206735341224943 : Int) * 22028701368206989331227738112 * 21512403679889638018777088 := rfl
  have hBridge77 : ((q11EdgeS001G014082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G014082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS001G014082Y * q11EdgeS001G014082F04AtanValue.hi)) = N3.frac (144965645662774206735341224943) (22028701368206989331227738112) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (27535876710258736664034672640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (7235624577453 : Int) * 27535876710258736664034672640000 ≤ (181207057072672486577016432357863 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8884057817370888352964896882688 rfl
  have hInt80 : (181207057072672486577016432357863 : Int) * 1099511627776 < ((7235624577453 : Int)+1) * 27535876710258736664034672640000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18651818892887848311069775757311 rfl
  have hBridge81 : (rdn ((q11EdgeS001G014082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G014082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS001G014082Y * q11EdgeS001G014082F04AtanValue.lo))) = N3.frac (7235624577453) 1099511627776 := root129_rdn_cert (7235624577453 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (22028701368206989331227738112 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((7235624577685 : Int)-1) * 22028701368206989331227738112 < (144965645662774206735341224943 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16052251460376894009151324159 rfl
  have hInt84 : (144965645662774206735341224943 : Int) * 1099511627776 ≤ (7235624577685 : Int) * 22028701368206989331227738112 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5976449907830095322076413952 rfl
  have hBridge85 : (rup ((q11EdgeS001G014082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G014082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS001G014082Y * q11EdgeS001G014082F04AtanValue.hi))) = N3.frac (7235624577685) 1099511627776 := root129_rup_cert (7235624577685 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G014082F04.g.lo = N3.frac (7235624577453) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (7235624577453 : Int) * 1099511627776 = (7235624577453 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G014082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G014082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS001G014082Y * q11EdgeS001G014082F04AtanValue.lo))) = q11EdgeS001G014082F04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G014082F04.g.hi = N3.frac (7235624577685) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7235624577685 : Int) * 1099511627776 = (7235624577685 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G014082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G014082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS001G014082Y * q11EdgeS001G014082F04AtanValue.hi))) = q11EdgeS001G014082F04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G014082F04.l.lo = N3.frac (4248288209235) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (4248288209235 : Int) * 2199023255552 = (4248288209235 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G014082F04LogValue.lo) = q11EdgeS001G014082F04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G014082F04.l.hi = N3.frac (2124144104651) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (2124144104651 : Int) * 1099511627776 = (2124144104651 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G014082F04LogValue.hi) = q11EdgeS001G014082F04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G014082F04.a.lo = N3.frac (855939112489) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (855939112489 : Int) * 549755813888 = (855939112489 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS001G014082F04AtanValue.lo = q11EdgeS001G014082F04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G014082F04.a.hi = N3.frac (427969556245) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (427969556245 : Int) * 274877906944 = (427969556245 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS001G014082F04AtanValue.hi = q11EdgeS001G014082F04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G014082F04_exact : edge (q11EdgeS001G014082X + frequencyEdge 4) q11EdgeS001G014082Y = q11EdgeS001G014082F04 := by
  rw [q11EdgeS001G014082F04U_exact]
  exact q11EdgeS001G014082F04AtU_exact

end Li2Lean.P0.Q11Data
end
