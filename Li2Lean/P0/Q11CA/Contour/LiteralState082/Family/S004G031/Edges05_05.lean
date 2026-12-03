/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G031.Coordinates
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
def q11EdgeS004G031082P05U : Rat := ((3117631534980459253213 : Rat) / 3193394913206731122500)
def q11EdgeS004G031082P05LogArgument : Rat := ((18810207048773161226954804584694993650823369 : Rat) / 10197771071694625798943297442010110006250000)
def q11EdgeS004G031082P05AtanArgument : Rat := ((3117631534980459253213 : Rat) / 3015058981325000000000)
theorem q11EdgeS004G031082P05U_exact : q11EdgeS004G031082X - pinnedEdge 5 = q11EdgeS004G031082P05U := by
  have hBridge1 : q11EdgeS004G031082X = N3.frac (11823704168072697970801) (6386789826413462245000) := rfl
  have hBridge2 : pinnedEdge 5 = N3.frac (28) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (6386789826413462245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3193394913206731122500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11823704168072697970801 : Int) * 32 - (28 : Int) * 6386789826413462245000) * (3193394913206731122500 : Int) = (3117631534980459253213 : Int) * 6386789826413462245000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G031082X - pinnedEdge 5) = N3.frac (3117631534980459253213) (3193394913206731122500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G031082P05U = N3.frac (3117631534980459253213) (3193394913206731122500) := rfl
  have hInt9 : (3193394913206731122500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3193394913206731122500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (3117631534980459253213 : Int) * 3193394913206731122500 = (3117631534980459253213 : Int) * 3193394913206731122500 := rfl
  have hBridge12 : (q11EdgeS004G031082X - pinnedEdge 5) = q11EdgeS004G031082P05U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G031082P05LogArgument_exact : q11EdgeS004G031082P05U ^ 2 + q11EdgeS004G031082Y ^ 2 = q11EdgeS004G031082P05LogArgument := by
  have hBridge1 : q11EdgeS004G031082P05U = N3.frac (3117631534980459253213) (3193394913206731122500) := rfl
  have hInt2 : (3193394913206731122500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (3193394913206731122500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (10197771071694625798943297442010110006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3117631534980459253213 : Int) * (3117631534980459253213 : Int) * (10197771071694625798943297442010110006250000 : Int) = (9719626387904614528199179584694993650823369 : Int) * 3193394913206731122500 * 3193394913206731122500 := rfl
  have hBridge6 : (q11EdgeS004G031082P05U * q11EdgeS004G031082P05U) = N3.frac (9719626387904614528199179584694993650823369) (10197771071694625798943297442010110006250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G031082P05U ^ 2) = (q11EdgeS004G031082P05U * q11EdgeS004G031082P05U) := pow_two q11EdgeS004G031082P05U
  have hBridge8 : (q11EdgeS004G031082P05U ^ 2) = N3.frac (9719626387904614528199179584694993650823369) (10197771071694625798943297442010110006250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G031082Y = N3.frac (1206023592530000000) (1277357965282692449) := rfl
  have hInt10 : (1277357965282692449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1277357965282692449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1631643371471140127830927590721617601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1206023592530000000 : Int) * (1206023592530000000 : Int) * (1631643371471140127830927590721617601 : Int) = (1454492905738967471800900000000000000 : Int) * 1277357965282692449 * 1277357965282692449 := rfl
  have hBridge14 : (q11EdgeS004G031082Y * q11EdgeS004G031082Y) = N3.frac (1454492905738967471800900000000000000) (1631643371471140127830927590721617601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G031082Y ^ 2) = (q11EdgeS004G031082Y * q11EdgeS004G031082Y) := pow_two q11EdgeS004G031082Y
  have hBridge16 : (q11EdgeS004G031082Y ^ 2) = N3.frac (1454492905738967471800900000000000000) (1631643371471140127830927590721617601) := hBridge15.trans hBridge14
  have hInt17 : (10197771071694625798943297442010110006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1631643371471140127830927590721617601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (10197771071694625798943297442010110006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((9719626387904614528199179584694993650823369 : Int) * 1631643371471140127830927590721617601 + (1454492905738967471800900000000000000 : Int) * 10197771071694625798943297442010110006250000) * (10197771071694625798943297442010110006250000 : Int) = (18810207048773161226954804584694993650823369 : Int) * 10197771071694625798943297442010110006250000 * 1631643371471140127830927590721617601 := rfl
  have hBridge21 : ((q11EdgeS004G031082P05U ^ 2) + (q11EdgeS004G031082Y ^ 2)) = N3.frac (18810207048773161226954804584694993650823369) (10197771071694625798943297442010110006250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G031082P05LogArgument = N3.frac (18810207048773161226954804584694993650823369) (10197771071694625798943297442010110006250000) := rfl
  have hInt23 : (10197771071694625798943297442010110006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (10197771071694625798943297442010110006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (18810207048773161226954804584694993650823369 : Int) * 10197771071694625798943297442010110006250000 = (18810207048773161226954804584694993650823369 : Int) * 10197771071694625798943297442010110006250000 := rfl
  have hBridge26 : ((q11EdgeS004G031082P05U ^ 2) + (q11EdgeS004G031082Y ^ 2)) = q11EdgeS004G031082P05LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G031082P05AtanArgument_exact : q11EdgeS004G031082P05U / q11EdgeS004G031082Y = q11EdgeS004G031082P05AtanArgument := by
  have hBridge1 : q11EdgeS004G031082P05U = N3.frac (3117631534980459253213) (3193394913206731122500) := rfl
  have hBridge2 : q11EdgeS004G031082Y = N3.frac (1206023592530000000) (1277357965282692449) := rfl
  have hInt3 : (3193394913206731122500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1277357965282692449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3015058981325000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1206023592530000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (3117631534980459253213 : Int) * 1277357965282692449 * (3015058981325000000000 : Int) = (3117631534980459253213 : Int) * 3193394913206731122500 * (1206023592530000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G031082P05U / q11EdgeS004G031082Y) = N3.frac (3117631534980459253213) (3015058981325000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G031082P05AtanArgument = N3.frac (3117631534980459253213) (3015058981325000000000) := rfl
  have hInt10 : (3015058981325000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (3015058981325000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3117631534980459253213 : Int) * 3015058981325000000000 = (3117631534980459253213 : Int) * 3015058981325000000000 := rfl
  have hBridge13 : (q11EdgeS004G031082P05U / q11EdgeS004G031082Y) = q11EdgeS004G031082P05AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G031082P05LogK : Int := 1
def q11EdgeS004G031082P05LogDown : Rat := ((1014047149401 : Rat) / 1099511627776)
def q11EdgeS004G031082P05LogUp : Rat := ((507023574701 : Rat) / 549755813888)
def q11EdgeS004G031082P05LogY : Rat := ((-85464478375 : Rat) / 2113558777177)
theorem q11EdgeS004G031082P05LogK_exact : logRed q11EdgeS004G031082P05LogArgument = q11EdgeS004G031082P05LogK := by
  have hBridge1 : q11EdgeS004G031082P05LogArgument = N3.frac (18810207048773161226954804584694993650823369) (10197771071694625798943297442010110006250000) := rfl
  have hInt2 : (10197771071694625798943297442010110006250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-3654537623584250531449197633754720756793271 : Int) * 18810207048773161226954804584694993650823369 + (6740944553850217840913489224073376084063883 : Int) * 10197771071694625798943297442010110006250000 = 1 := rfl
  have hBridge4 : q11EdgeS004G031082P05LogArgument.num = (18810207048773161226954804584694993650823369 : Int) ∧ q11EdgeS004G031082P05LogArgument.den = (10197771071694625798943297442010110006250000 : Nat) := N3.canonical hInt2 (-3654537623584250531449197633754720756793271) (6740944553850217840913489224073376084063883) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 143 ≤ 18810207048773161226954804584694993650823369 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (18810207048773161226954804584694993650823369 : Nat) < 2 ^ (143 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 18810207048773161226954804584694993650823369 = 143 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 142 ≤ 10197771071694625798943297442010110006250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (10197771071694625798943297442010110006250000 : Nat) < 2 ^ (142 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 10197771071694625798943297442010110006250000 = 142 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (10197771071694625798943297442010110006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (20395542143389251597886594884020220012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (18810207048773161226954804584694993650823369 : Int) * 1 * (20395542143389251597886594884020220012500000 : Int) = (18810207048773161226954804584694993650823369 : Int) * 10197771071694625798943297442010110006250000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS004G031082P05LogArgument / pow2z (1 : Int)) = N3.frac (18810207048773161226954804584694993650823369) (20395542143389251597886594884020220012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (20395542143389251597886594884020220012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20395542143389251597886594884020220012499999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (18810207048773161226954804584694993650823369 : Int) * 3 ≤ (4 : Int) * 20395542143389251597886594884020220012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 25151547427237522710681965781995899097529893 rfl
  have hBridge42 : (q11EdgeS004G031082P05LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (20395542143389251597886594884020220012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20395542143389251597886594884020220012499999 rfl
  have hInt45 : (2 : Int) * 20395542143389251597886594884020220012500000 ≤ (18810207048773161226954804584694993650823369 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15639536859540980485091223986044540927470107 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G031082P05LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (143 : Int) - 142 = 1 := rfl
  have he : (Nat.log2 q11EdgeS004G031082P05LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G031082P05LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 18810207048773161226954804584694993650823369 : Int) - (Nat.log2 10197771071694625798943297442010110006250000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G031082P05LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS004G031082P05LogDown_exact : rdn (q11EdgeS004G031082P05LogArgument / pow2z q11EdgeS004G031082P05LogK) = q11EdgeS004G031082P05LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G031082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G031082P05LogK]
  have hBridge8 : pow2z q11EdgeS004G031082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G031082P05LogArgument = N3.frac (18810207048773161226954804584694993650823369) (10197771071694625798943297442010110006250000) := rfl
  have hInt10 : (10197771071694625798943297442010110006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (20395542143389251597886594884020220012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (18810207048773161226954804584694993650823369 : Int) * 1 * (20395542143389251597886594884020220012500000 : Int) = (18810207048773161226954804584694993650823369 : Int) * 10197771071694625798943297442010110006250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G031082P05LogArgument / pow2z q11EdgeS004G031082P05LogK) = N3.frac (18810207048773161226954804584694993650823369) (20395542143389251597886594884020220012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (20395542143389251597886594884020220012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1014047149401 : Int) * 20395542143389251597886594884020220012500000 ≤ (18810207048773161226954804584694993650823369 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8335344850680698290765814974309824337797344 rfl
  have hInt18 : (18810207048773161226954804584694993650823369 : Int) * 1099511627776 < ((1014047149401 : Int)+1) * 20395542143389251597886594884020220012500000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12060197292708553307120779909710395674702655 rfl
  have hBridge19 : (rdn (q11EdgeS004G031082P05LogArgument / pow2z q11EdgeS004G031082P05LogK)) = N3.frac (1014047149401) 1099511627776 := root129_rdn_cert (1014047149401 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G031082P05LogDown = N3.frac (1014047149401) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1014047149401 : Int) * 1099511627776 = (1014047149401 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G031082P05LogArgument / pow2z q11EdgeS004G031082P05LogK)) = q11EdgeS004G031082P05LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G031082P05LogUp_exact : rup (q11EdgeS004G031082P05LogArgument / pow2z q11EdgeS004G031082P05LogK) = q11EdgeS004G031082P05LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G031082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G031082P05LogK]
  have hBridge8 : pow2z q11EdgeS004G031082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G031082P05LogArgument = N3.frac (18810207048773161226954804584694993650823369) (10197771071694625798943297442010110006250000) := rfl
  have hInt10 : (10197771071694625798943297442010110006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (20395542143389251597886594884020220012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (18810207048773161226954804584694993650823369 : Int) * 1 * (20395542143389251597886594884020220012500000 : Int) = (18810207048773161226954804584694993650823369 : Int) * 10197771071694625798943297442010110006250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G031082P05LogArgument / pow2z q11EdgeS004G031082P05LogK) = N3.frac (18810207048773161226954804584694993650823369) (20395542143389251597886594884020220012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (20395542143389251597886594884020220012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1014047149402 : Int)-1) * 20395542143389251597886594884020220012500000 < (18810207048773161226954804584694993650823369 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8335344850680698290765814974309824337797343 rfl
  have hInt18 : (18810207048773161226954804584694993650823369 : Int) * 1099511627776 ≤ (1014047149402 : Int) * 20395542143389251597886594884020220012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12060197292708553307120779909710395674702656 rfl
  have hBridge19 : (rup (q11EdgeS004G031082P05LogArgument / pow2z q11EdgeS004G031082P05LogK)) = N3.frac (1014047149402) 1099511627776 := root129_rup_cert (1014047149402 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G031082P05LogUp = N3.frac (507023574701) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1014047149402 : Int) * 549755813888 = (507023574701 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G031082P05LogArgument / pow2z q11EdgeS004G031082P05LogK)) = q11EdgeS004G031082P05LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G031082P05LogY_exact : logCoordinate q11EdgeS004G031082P05LogDown = q11EdgeS004G031082P05LogY := by
  have hBridge1 : q11EdgeS004G031082P05LogDown = N3.frac (1014047149401) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1014047149401 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-85464478375 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G031082P05LogDown - (1 : Rat)) = N3.frac (-85464478375) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1014047149401 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2113558777177 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G031082P05LogDown + (1 : Rat)) = N3.frac (2113558777177) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2113558777177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2113558777177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-85464478375 : Int) * 1099511627776 * (2113558777177 : Int) = (-85464478375 : Int) * 1099511627776 * (2113558777177 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G031082P05LogDown - (1 : Rat)) / (q11EdgeS004G031082P05LogDown + (1 : Rat))) = N3.frac (-85464478375) (2113558777177) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G031082P05LogDown = ((q11EdgeS004G031082P05LogDown - (1 : Rat)) / (q11EdgeS004G031082P05LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G031082P05LogDown = N3.frac (-85464478375) (2113558777177) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G031082P05LogY = N3.frac (-85464478375) (2113558777177) := rfl
  have hInt23 : (2113558777177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2113558777177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-85464478375 : Int) * 2113558777177 = (-85464478375 : Int) * 2113558777177 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G031082P05LogDown = q11EdgeS004G031082P05LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G031082P05LogH0 : Rat := ((1233426870310349000780631913286539032730845806632775655212051416617000002043179669965390528394106292546586760967541718083795132 : Rat) / 1232754320789374205812709753761259351473440455385328690714139108434518688303636170625404555241204084345145620742948552341310757)
def q11EdgeS004G031082P05LogH1 : Rat := ((92077384637591850195952944932904079758946511999347741367135726766655777958730475259513764958708456711 : Rat) / 275961103964327306783326635376827410614467225402753740599342680828089926243238494954311202594879670133)
def q11EdgeS004G031082P05LogH2 : Rat := ((61848160323557096006298161772174604522937121335531264278545205050199352141152 : Rat) / 308879594323571088777995015348151912284170228434672650362841743264821170471385)
def q11EdgeS004G031082P05LogH3 : Rat := ((1978086188513024125261775033777908195744153642041359 : Rat) / 13828992915150358974127175279380813067354076695477013)
def q11EdgeS004G031082P05LogH4 : Rat := ((49204175343976488480748244 : Rat) / 442245939753611618072843571)
def q11EdgeS004G031082P05LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G031082P05LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G031082P05LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G031082P05LogP1 : Rat := ((7304177063910842640625 : Rat) / 4467130704581935536089329)
def q11EdgeS004G031082P05LogP2 : Rat := ((53351002580961217817140588284730722900390625 : Rat) / 19955256731818699818365332293478806734998667670241)
def q11EdgeS004G031082P05LogP3 : Rat := ((389685169388505095743339119182936791160572107878891330718994140625 : Rat) / 89142740064522680744010105439582081467292995219241746136462263568490958289)
def q11EdgeS004G031082P05LogP4 : Rat := ((2846329476393730524885342927294761661545319679629719296833356047754030287265777587890625 : Rat) / 398212271232795536483876818725580679097355303611477259162110650545584309153302301521372586716998081)
def q11EdgeS004G031082P05LogP5 : Rat := ((20790094477808444713237711627916907795566921238485855516162400323872532913171088189669557847082614898681640625 : Rat) / 1778866263765330744318484493161990406166580743701773002473505206976217443439590433802892576105633599343644474376549137577649)
def q11EdgeS004G031082P05LogP6 : Rat := ((151854531241347908935144779984768826542769902956274760920849282243707109317431246054274555785095868124625427299179136753082275390625 : Rat) / 7946428106211057111495775103539954847435300902014419109953487444186220198327829579860127181455706582489659750932017049223359837493065670345537807521)
theorem q11EdgeS004G031082P05LogH6_exact : hsum (q11EdgeS004G031082P05LogY ^ 2) 6 0 = q11EdgeS004G031082P05LogH6 := by
  have hBridge1 : q11EdgeS004G031082P05LogY = N3.frac (-85464478375) (2113558777177) := rfl
  have hInt2 : (2113558777177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2113558777177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4467130704581935536089329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-85464478375 : Int) * (-85464478375 : Int) * (4467130704581935536089329 : Int) = (7304177063910842640625 : Int) * 2113558777177 * 2113558777177 := rfl
  have hBridge6 : (q11EdgeS004G031082P05LogY * q11EdgeS004G031082P05LogY) = N3.frac (7304177063910842640625) (4467130704581935536089329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G031082P05LogY ^ 2) = (q11EdgeS004G031082P05LogY * q11EdgeS004G031082P05LogY) := pow_two q11EdgeS004G031082P05LogY
  have hBridge8 : (q11EdgeS004G031082P05LogY ^ 2) = N3.frac (7304177063910842640625) (4467130704581935536089329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G031082P05LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G031082P05LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G031082P05LogH5_exact : hsum (q11EdgeS004G031082P05LogY ^ 2) 5 1 = q11EdgeS004G031082P05LogH5 := by
  have hBridge1 : q11EdgeS004G031082P05LogY = N3.frac (-85464478375) (2113558777177) := rfl
  have hInt2 : (2113558777177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2113558777177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4467130704581935536089329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-85464478375 : Int) * (-85464478375 : Int) * (4467130704581935536089329 : Int) = (7304177063910842640625 : Int) * 2113558777177 * 2113558777177 := rfl
  have hBridge6 : (q11EdgeS004G031082P05LogY * q11EdgeS004G031082P05LogY) = N3.frac (7304177063910842640625) (4467130704581935536089329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G031082P05LogY ^ 2) = (q11EdgeS004G031082P05LogY * q11EdgeS004G031082P05LogY) := pow_two q11EdgeS004G031082P05LogY
  have hBridge8 : (q11EdgeS004G031082P05LogY ^ 2) = N3.frac (7304177063910842640625) (4467130704581935536089329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G031082P05LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G031082P05LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4467130704581935536089329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7304177063910842640625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4467130704581935536089329 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G031082P05LogY ^ 2) * q11EdgeS004G031082P05LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G031082P05LogY ^ 2) * q11EdgeS004G031082P05LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G031082P05LogY ^ 2) * q11EdgeS004G031082P05LogH6)) = q11EdgeS004G031082P05LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G031082P05LogY ^ 2) 5 0 q11EdgeS004G031082P05LogH6 q11EdgeS004G031082P05LogH5 q11EdgeS004G031082P05LogH6_exact hBridge32
theorem q11EdgeS004G031082P05LogH4_exact : hsum (q11EdgeS004G031082P05LogY ^ 2) 4 2 = q11EdgeS004G031082P05LogH4 := by
  have hBridge1 : q11EdgeS004G031082P05LogY = N3.frac (-85464478375) (2113558777177) := rfl
  have hInt2 : (2113558777177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2113558777177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4467130704581935536089329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-85464478375 : Int) * (-85464478375 : Int) * (4467130704581935536089329 : Int) = (7304177063910842640625 : Int) * 2113558777177 * 2113558777177 := rfl
  have hBridge6 : (q11EdgeS004G031082P05LogY * q11EdgeS004G031082P05LogY) = N3.frac (7304177063910842640625) (4467130704581935536089329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G031082P05LogY ^ 2) = (q11EdgeS004G031082P05LogY * q11EdgeS004G031082P05LogY) := pow_two q11EdgeS004G031082P05LogY
  have hBridge8 : (q11EdgeS004G031082P05LogY ^ 2) = N3.frac (7304177063910842640625) (4467130704581935536089329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G031082P05LogH4 = N3.frac (49204175343976488480748244) (442245939753611618072843571) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G031082P05LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4467130704581935536089329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (49138437750401290896982619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7304177063910842640625 : Int) * (1 : Int) * (49138437750401290896982619 : Int) = (7304177063910842640625 : Int) * 4467130704581935536089329 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G031082P05LogY ^ 2) * q11EdgeS004G031082P05LogH5) = N3.frac (7304177063910842640625) (49138437750401290896982619) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (49138437750401290896982619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (442245939753611618072843571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 49138437750401290896982619 + (7304177063910842640625 : Int) * 9) * (442245939753611618072843571 : Int) = (49204175343976488480748244 : Int) * 9 * 49138437750401290896982619 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G031082P05LogY ^ 2) * q11EdgeS004G031082P05LogH5)) = N3.frac (49204175343976488480748244) (442245939753611618072843571) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (442245939753611618072843571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (442245939753611618072843571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (49204175343976488480748244 : Int) * 442245939753611618072843571 = (49204175343976488480748244 : Int) * 442245939753611618072843571 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G031082P05LogY ^ 2) * q11EdgeS004G031082P05LogH5)) = q11EdgeS004G031082P05LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G031082P05LogY ^ 2) 4 1 q11EdgeS004G031082P05LogH5 q11EdgeS004G031082P05LogH4 q11EdgeS004G031082P05LogH5_exact hBridge32
theorem q11EdgeS004G031082P05LogH3_exact : hsum (q11EdgeS004G031082P05LogY ^ 2) 3 3 = q11EdgeS004G031082P05LogH3 := by
  have hBridge1 : q11EdgeS004G031082P05LogY = N3.frac (-85464478375) (2113558777177) := rfl
  have hInt2 : (2113558777177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2113558777177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4467130704581935536089329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-85464478375 : Int) * (-85464478375 : Int) * (4467130704581935536089329 : Int) = (7304177063910842640625 : Int) * 2113558777177 * 2113558777177 := rfl
  have hBridge6 : (q11EdgeS004G031082P05LogY * q11EdgeS004G031082P05LogY) = N3.frac (7304177063910842640625) (4467130704581935536089329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G031082P05LogY ^ 2) = (q11EdgeS004G031082P05LogY * q11EdgeS004G031082P05LogY) := pow_two q11EdgeS004G031082P05LogY
  have hBridge8 : (q11EdgeS004G031082P05LogY ^ 2) = N3.frac (7304177063910842640625) (4467130704581935536089329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G031082P05LogH3 = N3.frac (1978086188513024125261775033777908195744153642041359) (13828992915150358974127175279380813067354076695477013) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G031082P05LogH4 = N3.frac (49204175343976488480748244) (442245939753611618072843571) := rfl
  have hInt19 : (4467130704581935536089329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (442245939753611618072843571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1975570416450051282018167897054401866764868099353859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7304177063910842640625 : Int) * (49204175343976488480748244 : Int) * (1975570416450051282018167897054401866764868099353859 : Int) = (359396008996120463372448103358046997040791812500 : Int) * 4467130704581935536089329 * 442245939753611618072843571 := rfl
  have hBridge23 : ((q11EdgeS004G031082P05LogY ^ 2) * q11EdgeS004G031082P05LogH4) = N3.frac (359396008996120463372448103358046997040791812500) (1975570416450051282018167897054401866764868099353859) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1975570416450051282018167897054401866764868099353859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (13828992915150358974127175279380813067354076695477013 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1975570416450051282018167897054401866764868099353859 + (359396008996120463372448103358046997040791812500 : Int) * 7) * (13828992915150358974127175279380813067354076695477013 : Int) = (1978086188513024125261775033777908195744153642041359 : Int) * 7 * 1975570416450051282018167897054401866764868099353859 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G031082P05LogY ^ 2) * q11EdgeS004G031082P05LogH4)) = N3.frac (1978086188513024125261775033777908195744153642041359) (13828992915150358974127175279380813067354076695477013) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (13828992915150358974127175279380813067354076695477013 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (13828992915150358974127175279380813067354076695477013 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1978086188513024125261775033777908195744153642041359 : Int) * 13828992915150358974127175279380813067354076695477013 = (1978086188513024125261775033777908195744153642041359 : Int) * 13828992915150358974127175279380813067354076695477013 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G031082P05LogY ^ 2) * q11EdgeS004G031082P05LogH4)) = q11EdgeS004G031082P05LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G031082P05LogY ^ 2) 3 2 q11EdgeS004G031082P05LogH4 q11EdgeS004G031082P05LogH3 q11EdgeS004G031082P05LogH4_exact hBridge32
theorem q11EdgeS004G031082P05LogH2_exact : hsum (q11EdgeS004G031082P05LogY ^ 2) 2 4 = q11EdgeS004G031082P05LogH2 := by
  have hBridge1 : q11EdgeS004G031082P05LogY = N3.frac (-85464478375) (2113558777177) := rfl
  have hInt2 : (2113558777177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2113558777177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4467130704581935536089329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-85464478375 : Int) * (-85464478375 : Int) * (4467130704581935536089329 : Int) = (7304177063910842640625 : Int) * 2113558777177 * 2113558777177 := rfl
  have hBridge6 : (q11EdgeS004G031082P05LogY * q11EdgeS004G031082P05LogY) = N3.frac (7304177063910842640625) (4467130704581935536089329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G031082P05LogY ^ 2) = (q11EdgeS004G031082P05LogY * q11EdgeS004G031082P05LogY) := pow_two q11EdgeS004G031082P05LogY
  have hBridge8 : (q11EdgeS004G031082P05LogY ^ 2) = N3.frac (7304177063910842640625) (4467130704581935536089329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G031082P05LogH2 = N3.frac (61848160323557096006298161772174604522937121335531264278545205050199352141152) (308879594323571088777995015348151912284170228434672650362841743264821170471385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G031082P05LogH3 = N3.frac (1978086188513024125261775033777908195744153642041359) (13828992915150358974127175279380813067354076695477013) := rfl
  have hInt19 : (4467130704581935536089329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (13828992915150358974127175279380813067354076695477013 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (61775918864714217755599003069630382456834045686934530072568348652964234094277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7304177063910842640625 : Int) * (1978086188513024125261775033777908195744153642041359 : Int) * (61775918864714217755599003069630382456834045686934530072568348652964234094277 : Int) = (14448291768575650139831740508844413220615129719346841195371279447023609375 : Int) * 4467130704581935536089329 * 13828992915150358974127175279380813067354076695477013 := rfl
  have hBridge23 : ((q11EdgeS004G031082P05LogY ^ 2) * q11EdgeS004G031082P05LogH3) = N3.frac (14448291768575650139831740508844413220615129719346841195371279447023609375) (61775918864714217755599003069630382456834045686934530072568348652964234094277) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (61775918864714217755599003069630382456834045686934530072568348652964234094277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (308879594323571088777995015348151912284170228434672650362841743264821170471385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 61775918864714217755599003069630382456834045686934530072568348652964234094277 + (14448291768575650139831740508844413220615129719346841195371279447023609375 : Int) * 5) * (308879594323571088777995015348151912284170228434672650362841743264821170471385 : Int) = (61848160323557096006298161772174604522937121335531264278545205050199352141152 : Int) * 5 * 61775918864714217755599003069630382456834045686934530072568348652964234094277 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G031082P05LogY ^ 2) * q11EdgeS004G031082P05LogH3)) = N3.frac (61848160323557096006298161772174604522937121335531264278545205050199352141152) (308879594323571088777995015348151912284170228434672650362841743264821170471385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (308879594323571088777995015348151912284170228434672650362841743264821170471385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (308879594323571088777995015348151912284170228434672650362841743264821170471385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (61848160323557096006298161772174604522937121335531264278545205050199352141152 : Int) * 308879594323571088777995015348151912284170228434672650362841743264821170471385 = (61848160323557096006298161772174604522937121335531264278545205050199352141152 : Int) * 308879594323571088777995015348151912284170228434672650362841743264821170471385 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G031082P05LogY ^ 2) * q11EdgeS004G031082P05LogH3)) = q11EdgeS004G031082P05LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G031082P05LogY ^ 2) 2 3 q11EdgeS004G031082P05LogH3 q11EdgeS004G031082P05LogH2 q11EdgeS004G031082P05LogH3_exact hBridge32
theorem q11EdgeS004G031082P05LogH1_exact : hsum (q11EdgeS004G031082P05LogY ^ 2) 1 5 = q11EdgeS004G031082P05LogH1 := by
  have hBridge1 : q11EdgeS004G031082P05LogY = N3.frac (-85464478375) (2113558777177) := rfl
  have hInt2 : (2113558777177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2113558777177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4467130704581935536089329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-85464478375 : Int) * (-85464478375 : Int) * (4467130704581935536089329 : Int) = (7304177063910842640625 : Int) * 2113558777177 * 2113558777177 := rfl
  have hBridge6 : (q11EdgeS004G031082P05LogY * q11EdgeS004G031082P05LogY) = N3.frac (7304177063910842640625) (4467130704581935536089329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G031082P05LogY ^ 2) = (q11EdgeS004G031082P05LogY * q11EdgeS004G031082P05LogY) := pow_two q11EdgeS004G031082P05LogY
  have hBridge8 : (q11EdgeS004G031082P05LogY ^ 2) = N3.frac (7304177063910842640625) (4467130704581935536089329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G031082P05LogH1 = N3.frac (92077384637591850195952944932904079758946511999347741367135726766655777958730475259513764958708456711) (275961103964327306783326635376827410614467225402753740599342680828089926243238494954311202594879670133) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G031082P05LogH2 = N3.frac (61848160323557096006298161772174604522937121335531264278545205050199352141152) (308879594323571088777995015348151912284170228434672650362841743264821170471385) := rfl
  have hInt19 : (4467130704581935536089329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (308879594323571088777995015348151912284170228434672650362841743264821170471385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (275961103964327306783326635376827410614467225402753740599342680828089926243238494954311202594879670133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7304177063910842640625 : Int) * (61848160323557096006298161772174604522937121335531264278545205050199352141152 : Int) * (275961103964327306783326635376827410614467225402753740599342680828089926243238494954311202594879670133 : Int) = (90349982816081268177399807294942887457436865096494500688166490625802544317643608076697427081900000 : Int) * 4467130704581935536089329 * 308879594323571088777995015348151912284170228434672650362841743264821170471385 := rfl
  have hBridge23 : ((q11EdgeS004G031082P05LogY ^ 2) * q11EdgeS004G031082P05LogH2) = N3.frac (90349982816081268177399807294942887457436865096494500688166490625802544317643608076697427081900000) (275961103964327306783326635376827410614467225402753740599342680828089926243238494954311202594879670133) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (275961103964327306783326635376827410614467225402753740599342680828089926243238494954311202594879670133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (275961103964327306783326635376827410614467225402753740599342680828089926243238494954311202594879670133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 275961103964327306783326635376827410614467225402753740599342680828089926243238494954311202594879670133 + (90349982816081268177399807294942887457436865096494500688166490625802544317643608076697427081900000 : Int) * 3) * (275961103964327306783326635376827410614467225402753740599342680828089926243238494954311202594879670133 : Int) = (92077384637591850195952944932904079758946511999347741367135726766655777958730475259513764958708456711 : Int) * 3 * 275961103964327306783326635376827410614467225402753740599342680828089926243238494954311202594879670133 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G031082P05LogY ^ 2) * q11EdgeS004G031082P05LogH2)) = N3.frac (92077384637591850195952944932904079758946511999347741367135726766655777958730475259513764958708456711) (275961103964327306783326635376827410614467225402753740599342680828089926243238494954311202594879670133) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (275961103964327306783326635376827410614467225402753740599342680828089926243238494954311202594879670133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (275961103964327306783326635376827410614467225402753740599342680828089926243238494954311202594879670133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (92077384637591850195952944932904079758946511999347741367135726766655777958730475259513764958708456711 : Int) * 275961103964327306783326635376827410614467225402753740599342680828089926243238494954311202594879670133 = (92077384637591850195952944932904079758946511999347741367135726766655777958730475259513764958708456711 : Int) * 275961103964327306783326635376827410614467225402753740599342680828089926243238494954311202594879670133 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G031082P05LogY ^ 2) * q11EdgeS004G031082P05LogH2)) = q11EdgeS004G031082P05LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G031082P05LogY ^ 2) 1 4 q11EdgeS004G031082P05LogH2 q11EdgeS004G031082P05LogH1 q11EdgeS004G031082P05LogH2_exact hBridge32
theorem q11EdgeS004G031082P05LogH0_exact : hsum (q11EdgeS004G031082P05LogY ^ 2) 0 6 = q11EdgeS004G031082P05LogH0 := by
  have hBridge1 : q11EdgeS004G031082P05LogY = N3.frac (-85464478375) (2113558777177) := rfl
  have hInt2 : (2113558777177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2113558777177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4467130704581935536089329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-85464478375 : Int) * (-85464478375 : Int) * (4467130704581935536089329 : Int) = (7304177063910842640625 : Int) * 2113558777177 * 2113558777177 := rfl
  have hBridge6 : (q11EdgeS004G031082P05LogY * q11EdgeS004G031082P05LogY) = N3.frac (7304177063910842640625) (4467130704581935536089329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G031082P05LogY ^ 2) = (q11EdgeS004G031082P05LogY * q11EdgeS004G031082P05LogY) := pow_two q11EdgeS004G031082P05LogY
  have hBridge8 : (q11EdgeS004G031082P05LogY ^ 2) = N3.frac (7304177063910842640625) (4467130704581935536089329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G031082P05LogH0 = N3.frac (1233426870310349000780631913286539032730845806632775655212051416617000002043179669965390528394106292546586760967541718083795132) (1232754320789374205812709753761259351473440455385328690714139108434518688303636170625404555241204084345145620742948552341310757) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G031082P05LogH1 = N3.frac (92077384637591850195952944932904079758946511999347741367135726766655777958730475259513764958708456711) (275961103964327306783326635376827410614467225402753740599342680828089926243238494954311202594879670133) := rfl
  have hInt19 : (4467130704581935536089329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (275961103964327306783326635376827410614467225402753740599342680828089926243238494954311202594879670133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1232754320789374205812709753761259351473440455385328690714139108434518688303636170625404555241204084345145620742948552341310757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7304177063910842640625 : Int) * (92077384637591850195952944932904079758946511999347741367135726766655777958730475259513764958708456711 : Int) * (1232754320789374205812709753761259351473440455385328690714139108434518688303636170625404555241204084345145620742948552341310757 : Int) = (672549520974794967922159525279681257405351247446964497912308182481313739543499339985973152902208201441140224593165742484375 : Int) * 4467130704581935536089329 * 275961103964327306783326635376827410614467225402753740599342680828089926243238494954311202594879670133 := rfl
  have hBridge23 : ((q11EdgeS004G031082P05LogY ^ 2) * q11EdgeS004G031082P05LogH1) = N3.frac (672549520974794967922159525279681257405351247446964497912308182481313739543499339985973152902208201441140224593165742484375) (1232754320789374205812709753761259351473440455385328690714139108434518688303636170625404555241204084345145620742948552341310757) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1232754320789374205812709753761259351473440455385328690714139108434518688303636170625404555241204084345145620742948552341310757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1232754320789374205812709753761259351473440455385328690714139108434518688303636170625404555241204084345145620742948552341310757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1232754320789374205812709753761259351473440455385328690714139108434518688303636170625404555241204084345145620742948552341310757 + (672549520974794967922159525279681257405351247446964497912308182481313739543499339985973152902208201441140224593165742484375 : Int) * 1) * (1232754320789374205812709753761259351473440455385328690714139108434518688303636170625404555241204084345145620742948552341310757 : Int) = (1233426870310349000780631913286539032730845806632775655212051416617000002043179669965390528394106292546586760967541718083795132 : Int) * 1 * 1232754320789374205812709753761259351473440455385328690714139108434518688303636170625404555241204084345145620742948552341310757 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G031082P05LogY ^ 2) * q11EdgeS004G031082P05LogH1)) = N3.frac (1233426870310349000780631913286539032730845806632775655212051416617000002043179669965390528394106292546586760967541718083795132) (1232754320789374205812709753761259351473440455385328690714139108434518688303636170625404555241204084345145620742948552341310757) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1232754320789374205812709753761259351473440455385328690714139108434518688303636170625404555241204084345145620742948552341310757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1232754320789374205812709753761259351473440455385328690714139108434518688303636170625404555241204084345145620742948552341310757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1233426870310349000780631913286539032730845806632775655212051416617000002043179669965390528394106292546586760967541718083795132 : Int) * 1232754320789374205812709753761259351473440455385328690714139108434518688303636170625404555241204084345145620742948552341310757 = (1233426870310349000780631913286539032730845806632775655212051416617000002043179669965390528394106292546586760967541718083795132 : Int) * 1232754320789374205812709753761259351473440455385328690714139108434518688303636170625404555241204084345145620742948552341310757 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G031082P05LogY ^ 2) * q11EdgeS004G031082P05LogH1)) = q11EdgeS004G031082P05LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G031082P05LogY ^ 2) 0 5 q11EdgeS004G031082P05LogH1 q11EdgeS004G031082P05LogH0 q11EdgeS004G031082P05LogH1_exact hBridge32
theorem q11EdgeS004G031082P05LogP0_exact : (q11EdgeS004G031082P05LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G031082P05LogP0 := by
  have hBridge1 : q11EdgeS004G031082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G031082P05LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G031082P05LogP1_exact : (q11EdgeS004G031082P05LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G031082P05LogP1 := by
  have hBridge1 : q11EdgeS004G031082P05LogP1 = N3.frac (7304177063910842640625) (4467130704581935536089329) := rfl
  have hBridge2 : q11EdgeS004G031082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G031082P05LogY = N3.frac (-85464478375) (2113558777177) := rfl
  have hInt4 : (2113558777177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2113558777177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4467130704581935536089329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-85464478375 : Int) * (-85464478375 : Int) * (4467130704581935536089329 : Int) = (7304177063910842640625 : Int) * 2113558777177 * 2113558777177 := rfl
  have hBridge8 : (q11EdgeS004G031082P05LogY * q11EdgeS004G031082P05LogY) = N3.frac (7304177063910842640625) (4467130704581935536089329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G031082P05LogY ^ 2) = (q11EdgeS004G031082P05LogY * q11EdgeS004G031082P05LogY) := pow_two q11EdgeS004G031082P05LogY
  have hBridge10 : (q11EdgeS004G031082P05LogY ^ 2) = N3.frac (7304177063910842640625) (4467130704581935536089329) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4467130704581935536089329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4467130704581935536089329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (7304177063910842640625 : Int) * (4467130704581935536089329 : Int) = (7304177063910842640625 : Int) * 1 * 4467130704581935536089329 := rfl
  have hBridge15 : (q11EdgeS004G031082P05LogP0 * (q11EdgeS004G031082P05LogY ^ 2)) = N3.frac (7304177063910842640625) (4467130704581935536089329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4467130704581935536089329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4467130704581935536089329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7304177063910842640625 : Int) * 4467130704581935536089329 = (7304177063910842640625 : Int) * 4467130704581935536089329 := rfl
  have hBridge19 : (q11EdgeS004G031082P05LogP0 * (q11EdgeS004G031082P05LogY ^ 2)) = q11EdgeS004G031082P05LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G031082P05LogY ^ 2) 0 q11EdgeS004G031082P05LogP0 q11EdgeS004G031082P05LogP1 q11EdgeS004G031082P05LogP0_exact hBridge19
theorem q11EdgeS004G031082P05LogP2_exact : (q11EdgeS004G031082P05LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G031082P05LogP2 := by
  have hBridge1 : q11EdgeS004G031082P05LogP2 = N3.frac (53351002580961217817140588284730722900390625) (19955256731818699818365332293478806734998667670241) := rfl
  have hBridge2 : q11EdgeS004G031082P05LogP1 = N3.frac (7304177063910842640625) (4467130704581935536089329) := rfl
  have hBridge3 : q11EdgeS004G031082P05LogY = N3.frac (-85464478375) (2113558777177) := rfl
  have hInt4 : (2113558777177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2113558777177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4467130704581935536089329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-85464478375 : Int) * (-85464478375 : Int) * (4467130704581935536089329 : Int) = (7304177063910842640625 : Int) * 2113558777177 * 2113558777177 := rfl
  have hBridge8 : (q11EdgeS004G031082P05LogY * q11EdgeS004G031082P05LogY) = N3.frac (7304177063910842640625) (4467130704581935536089329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G031082P05LogY ^ 2) = (q11EdgeS004G031082P05LogY * q11EdgeS004G031082P05LogY) := pow_two q11EdgeS004G031082P05LogY
  have hBridge10 : (q11EdgeS004G031082P05LogY ^ 2) = N3.frac (7304177063910842640625) (4467130704581935536089329) := hBridge9.trans hBridge8
  have hInt11 : (4467130704581935536089329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4467130704581935536089329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (19955256731818699818365332293478806734998667670241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7304177063910842640625 : Int) * (7304177063910842640625 : Int) * (19955256731818699818365332293478806734998667670241 : Int) = (53351002580961217817140588284730722900390625 : Int) * 4467130704581935536089329 * 4467130704581935536089329 := rfl
  have hBridge15 : (q11EdgeS004G031082P05LogP1 * (q11EdgeS004G031082P05LogY ^ 2)) = N3.frac (53351002580961217817140588284730722900390625) (19955256731818699818365332293478806734998667670241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (19955256731818699818365332293478806734998667670241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (19955256731818699818365332293478806734998667670241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (53351002580961217817140588284730722900390625 : Int) * 19955256731818699818365332293478806734998667670241 = (53351002580961217817140588284730722900390625 : Int) * 19955256731818699818365332293478806734998667670241 := rfl
  have hBridge19 : (q11EdgeS004G031082P05LogP1 * (q11EdgeS004G031082P05LogY ^ 2)) = q11EdgeS004G031082P05LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G031082P05LogY ^ 2) 1 q11EdgeS004G031082P05LogP1 q11EdgeS004G031082P05LogP2 q11EdgeS004G031082P05LogP1_exact hBridge19
theorem q11EdgeS004G031082P05LogP3_exact : (q11EdgeS004G031082P05LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G031082P05LogP3 := by
  have hBridge1 : q11EdgeS004G031082P05LogP3 = N3.frac (389685169388505095743339119182936791160572107878891330718994140625) (89142740064522680744010105439582081467292995219241746136462263568490958289) := rfl
  have hBridge2 : q11EdgeS004G031082P05LogP2 = N3.frac (53351002580961217817140588284730722900390625) (19955256731818699818365332293478806734998667670241) := rfl
  have hBridge3 : q11EdgeS004G031082P05LogY = N3.frac (-85464478375) (2113558777177) := rfl
  have hInt4 : (2113558777177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2113558777177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4467130704581935536089329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-85464478375 : Int) * (-85464478375 : Int) * (4467130704581935536089329 : Int) = (7304177063910842640625 : Int) * 2113558777177 * 2113558777177 := rfl
  have hBridge8 : (q11EdgeS004G031082P05LogY * q11EdgeS004G031082P05LogY) = N3.frac (7304177063910842640625) (4467130704581935536089329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G031082P05LogY ^ 2) = (q11EdgeS004G031082P05LogY * q11EdgeS004G031082P05LogY) := pow_two q11EdgeS004G031082P05LogY
  have hBridge10 : (q11EdgeS004G031082P05LogY ^ 2) = N3.frac (7304177063910842640625) (4467130704581935536089329) := hBridge9.trans hBridge8
  have hInt11 : (19955256731818699818365332293478806734998667670241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4467130704581935536089329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (89142740064522680744010105439582081467292995219241746136462263568490958289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (53351002580961217817140588284730722900390625 : Int) * (7304177063910842640625 : Int) * (89142740064522680744010105439582081467292995219241746136462263568490958289 : Int) = (389685169388505095743339119182936791160572107878891330718994140625 : Int) * 19955256731818699818365332293478806734998667670241 * 4467130704581935536089329 := rfl
  have hBridge15 : (q11EdgeS004G031082P05LogP2 * (q11EdgeS004G031082P05LogY ^ 2)) = N3.frac (389685169388505095743339119182936791160572107878891330718994140625) (89142740064522680744010105439582081467292995219241746136462263568490958289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (89142740064522680744010105439582081467292995219241746136462263568490958289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (89142740064522680744010105439582081467292995219241746136462263568490958289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (389685169388505095743339119182936791160572107878891330718994140625 : Int) * 89142740064522680744010105439582081467292995219241746136462263568490958289 = (389685169388505095743339119182936791160572107878891330718994140625 : Int) * 89142740064522680744010105439582081467292995219241746136462263568490958289 := rfl
  have hBridge19 : (q11EdgeS004G031082P05LogP2 * (q11EdgeS004G031082P05LogY ^ 2)) = q11EdgeS004G031082P05LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G031082P05LogY ^ 2) 2 q11EdgeS004G031082P05LogP2 q11EdgeS004G031082P05LogP3 q11EdgeS004G031082P05LogP2_exact hBridge19
theorem q11EdgeS004G031082P05LogP4_exact : (q11EdgeS004G031082P05LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G031082P05LogP4 := by
  have hBridge1 : q11EdgeS004G031082P05LogP4 = N3.frac (2846329476393730524885342927294761661545319679629719296833356047754030287265777587890625) (398212271232795536483876818725580679097355303611477259162110650545584309153302301521372586716998081) := rfl
  have hBridge2 : q11EdgeS004G031082P05LogP3 = N3.frac (389685169388505095743339119182936791160572107878891330718994140625) (89142740064522680744010105439582081467292995219241746136462263568490958289) := rfl
  have hBridge3 : q11EdgeS004G031082P05LogY = N3.frac (-85464478375) (2113558777177) := rfl
  have hInt4 : (2113558777177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2113558777177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4467130704581935536089329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-85464478375 : Int) * (-85464478375 : Int) * (4467130704581935536089329 : Int) = (7304177063910842640625 : Int) * 2113558777177 * 2113558777177 := rfl
  have hBridge8 : (q11EdgeS004G031082P05LogY * q11EdgeS004G031082P05LogY) = N3.frac (7304177063910842640625) (4467130704581935536089329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G031082P05LogY ^ 2) = (q11EdgeS004G031082P05LogY * q11EdgeS004G031082P05LogY) := pow_two q11EdgeS004G031082P05LogY
  have hBridge10 : (q11EdgeS004G031082P05LogY ^ 2) = N3.frac (7304177063910842640625) (4467130704581935536089329) := hBridge9.trans hBridge8
  have hInt11 : (89142740064522680744010105439582081467292995219241746136462263568490958289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4467130704581935536089329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (398212271232795536483876818725580679097355303611477259162110650545584309153302301521372586716998081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (389685169388505095743339119182936791160572107878891330718994140625 : Int) * (7304177063910842640625 : Int) * (398212271232795536483876818725580679097355303611477259162110650545584309153302301521372586716998081 : Int) = (2846329476393730524885342927294761661545319679629719296833356047754030287265777587890625 : Int) * 89142740064522680744010105439582081467292995219241746136462263568490958289 * 4467130704581935536089329 := rfl
  have hBridge15 : (q11EdgeS004G031082P05LogP3 * (q11EdgeS004G031082P05LogY ^ 2)) = N3.frac (2846329476393730524885342927294761661545319679629719296833356047754030287265777587890625) (398212271232795536483876818725580679097355303611477259162110650545584309153302301521372586716998081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (398212271232795536483876818725580679097355303611477259162110650545584309153302301521372586716998081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (398212271232795536483876818725580679097355303611477259162110650545584309153302301521372586716998081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2846329476393730524885342927294761661545319679629719296833356047754030287265777587890625 : Int) * 398212271232795536483876818725580679097355303611477259162110650545584309153302301521372586716998081 = (2846329476393730524885342927294761661545319679629719296833356047754030287265777587890625 : Int) * 398212271232795536483876818725580679097355303611477259162110650545584309153302301521372586716998081 := rfl
  have hBridge19 : (q11EdgeS004G031082P05LogP3 * (q11EdgeS004G031082P05LogY ^ 2)) = q11EdgeS004G031082P05LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G031082P05LogY ^ 2) 3 q11EdgeS004G031082P05LogP3 q11EdgeS004G031082P05LogP4 q11EdgeS004G031082P05LogP3_exact hBridge19
theorem q11EdgeS004G031082P05LogP5_exact : (q11EdgeS004G031082P05LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G031082P05LogP5 := by
  have hBridge1 : q11EdgeS004G031082P05LogP5 = N3.frac (20790094477808444713237711627916907795566921238485855516162400323872532913171088189669557847082614898681640625) (1778866263765330744318484493161990406166580743701773002473505206976217443439590433802892576105633599343644474376549137577649) := rfl
  have hBridge2 : q11EdgeS004G031082P05LogP4 = N3.frac (2846329476393730524885342927294761661545319679629719296833356047754030287265777587890625) (398212271232795536483876818725580679097355303611477259162110650545584309153302301521372586716998081) := rfl
  have hBridge3 : q11EdgeS004G031082P05LogY = N3.frac (-85464478375) (2113558777177) := rfl
  have hInt4 : (2113558777177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2113558777177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4467130704581935536089329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-85464478375 : Int) * (-85464478375 : Int) * (4467130704581935536089329 : Int) = (7304177063910842640625 : Int) * 2113558777177 * 2113558777177 := rfl
  have hBridge8 : (q11EdgeS004G031082P05LogY * q11EdgeS004G031082P05LogY) = N3.frac (7304177063910842640625) (4467130704581935536089329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G031082P05LogY ^ 2) = (q11EdgeS004G031082P05LogY * q11EdgeS004G031082P05LogY) := pow_two q11EdgeS004G031082P05LogY
  have hBridge10 : (q11EdgeS004G031082P05LogY ^ 2) = N3.frac (7304177063910842640625) (4467130704581935536089329) := hBridge9.trans hBridge8
  have hInt11 : (398212271232795536483876818725580679097355303611477259162110650545584309153302301521372586716998081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4467130704581935536089329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1778866263765330744318484493161990406166580743701773002473505206976217443439590433802892576105633599343644474376549137577649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2846329476393730524885342927294761661545319679629719296833356047754030287265777587890625 : Int) * (7304177063910842640625 : Int) * (1778866263765330744318484493161990406166580743701773002473505206976217443439590433802892576105633599343644474376549137577649 : Int) = (20790094477808444713237711627916907795566921238485855516162400323872532913171088189669557847082614898681640625 : Int) * 398212271232795536483876818725580679097355303611477259162110650545584309153302301521372586716998081 * 4467130704581935536089329 := rfl
  have hBridge15 : (q11EdgeS004G031082P05LogP4 * (q11EdgeS004G031082P05LogY ^ 2)) = N3.frac (20790094477808444713237711627916907795566921238485855516162400323872532913171088189669557847082614898681640625) (1778866263765330744318484493161990406166580743701773002473505206976217443439590433802892576105633599343644474376549137577649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1778866263765330744318484493161990406166580743701773002473505206976217443439590433802892576105633599343644474376549137577649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1778866263765330744318484493161990406166580743701773002473505206976217443439590433802892576105633599343644474376549137577649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (20790094477808444713237711627916907795566921238485855516162400323872532913171088189669557847082614898681640625 : Int) * 1778866263765330744318484493161990406166580743701773002473505206976217443439590433802892576105633599343644474376549137577649 = (20790094477808444713237711627916907795566921238485855516162400323872532913171088189669557847082614898681640625 : Int) * 1778866263765330744318484493161990406166580743701773002473505206976217443439590433802892576105633599343644474376549137577649 := rfl
  have hBridge19 : (q11EdgeS004G031082P05LogP4 * (q11EdgeS004G031082P05LogY ^ 2)) = q11EdgeS004G031082P05LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G031082P05LogY ^ 2) 4 q11EdgeS004G031082P05LogP4 q11EdgeS004G031082P05LogP5 q11EdgeS004G031082P05LogP4_exact hBridge19
theorem q11EdgeS004G031082P05LogP6_exact : (q11EdgeS004G031082P05LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G031082P05LogP6 := by
  have hBridge1 : q11EdgeS004G031082P05LogP6 = N3.frac (151854531241347908935144779984768826542769902956274760920849282243707109317431246054274555785095868124625427299179136753082275390625) (7946428106211057111495775103539954847435300902014419109953487444186220198327829579860127181455706582489659750932017049223359837493065670345537807521) := rfl
  have hBridge2 : q11EdgeS004G031082P05LogP5 = N3.frac (20790094477808444713237711627916907795566921238485855516162400323872532913171088189669557847082614898681640625) (1778866263765330744318484493161990406166580743701773002473505206976217443439590433802892576105633599343644474376549137577649) := rfl
  have hBridge3 : q11EdgeS004G031082P05LogY = N3.frac (-85464478375) (2113558777177) := rfl
  have hInt4 : (2113558777177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2113558777177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4467130704581935536089329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-85464478375 : Int) * (-85464478375 : Int) * (4467130704581935536089329 : Int) = (7304177063910842640625 : Int) * 2113558777177 * 2113558777177 := rfl
  have hBridge8 : (q11EdgeS004G031082P05LogY * q11EdgeS004G031082P05LogY) = N3.frac (7304177063910842640625) (4467130704581935536089329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G031082P05LogY ^ 2) = (q11EdgeS004G031082P05LogY * q11EdgeS004G031082P05LogY) := pow_two q11EdgeS004G031082P05LogY
  have hBridge10 : (q11EdgeS004G031082P05LogY ^ 2) = N3.frac (7304177063910842640625) (4467130704581935536089329) := hBridge9.trans hBridge8
  have hInt11 : (1778866263765330744318484493161990406166580743701773002473505206976217443439590433802892576105633599343644474376549137577649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4467130704581935536089329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (7946428106211057111495775103539954847435300902014419109953487444186220198327829579860127181455706582489659750932017049223359837493065670345537807521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (20790094477808444713237711627916907795566921238485855516162400323872532913171088189669557847082614898681640625 : Int) * (7304177063910842640625 : Int) * (7946428106211057111495775103539954847435300902014419109953487444186220198327829579860127181455706582489659750932017049223359837493065670345537807521 : Int) = (151854531241347908935144779984768826542769902956274760920849282243707109317431246054274555785095868124625427299179136753082275390625 : Int) * 1778866263765330744318484493161990406166580743701773002473505206976217443439590433802892576105633599343644474376549137577649 * 4467130704581935536089329 := rfl
  have hBridge15 : (q11EdgeS004G031082P05LogP5 * (q11EdgeS004G031082P05LogY ^ 2)) = N3.frac (151854531241347908935144779984768826542769902956274760920849282243707109317431246054274555785095868124625427299179136753082275390625) (7946428106211057111495775103539954847435300902014419109953487444186220198327829579860127181455706582489659750932017049223359837493065670345537807521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (7946428106211057111495775103539954847435300902014419109953487444186220198327829579860127181455706582489659750932017049223359837493065670345537807521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (7946428106211057111495775103539954847435300902014419109953487444186220198327829579860127181455706582489659750932017049223359837493065670345537807521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (151854531241347908935144779984768826542769902956274760920849282243707109317431246054274555785095868124625427299179136753082275390625 : Int) * 7946428106211057111495775103539954847435300902014419109953487444186220198327829579860127181455706582489659750932017049223359837493065670345537807521 = (151854531241347908935144779984768826542769902956274760920849282243707109317431246054274555785095868124625427299179136753082275390625 : Int) * 7946428106211057111495775103539954847435300902014419109953487444186220198327829579860127181455706582489659750932017049223359837493065670345537807521 := rfl
  have hBridge19 : (q11EdgeS004G031082P05LogP5 * (q11EdgeS004G031082P05LogY ^ 2)) = q11EdgeS004G031082P05LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G031082P05LogY ^ 2) 5 q11EdgeS004G031082P05LogP5 q11EdgeS004G031082P05LogP6 q11EdgeS004G031082P05LogP5_exact hBridge19
def q11EdgeS004G031082P05LogPositive : QI := ⟨((336577263951 : Rat) / 549755813888), ((21036078997 : Rat) / 34359738368)⟩
theorem q11EdgeS004G031082P05LogPositive_exact : logPos q11EdgeS004G031082P05LogArgument q11EdgeS004G031082P05LogK = q11EdgeS004G031082P05LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G031082P05LogArgument q11EdgeS004G031082P05LogK q11EdgeS004G031082P05LogDown q11EdgeS004G031082P05LogUp q11EdgeS004G031082P05LogY q11EdgeS004G031082P05LogH0 q11EdgeS004G031082P05LogP6 q11EdgeS004G031082P05LogPositive
    q11EdgeS004G031082P05LogDown_exact q11EdgeS004G031082P05LogUp_exact q11EdgeS004G031082P05LogY_exact q11EdgeS004G031082P05LogH0_exact q11EdgeS004G031082P05LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G031082P05LogDown = N3.frac (1014047149401) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G031082P05LogUp = N3.frac (507023574701) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G031082P05LogY = N3.frac (-85464478375) (2113558777177) := rfl
  have hBridge7 : q11EdgeS004G031082P05LogH0 = N3.frac (1233426870310349000780631913286539032730845806632775655212051416617000002043179669965390528394106292546586760967541718083795132) (1232754320789374205812709753761259351473440455385328690714139108434518688303636170625404555241204084345145620742948552341310757) := rfl
  have hBridge8 : q11EdgeS004G031082P05LogP6 = N3.frac (151854531241347908935144779984768826542769902956274760920849282243707109317431246054274555785095868124625427299179136753082275390625) (7946428106211057111495775103539954847435300902014419109953487444186220198327829579860127181455706582489659750932017049223359837493065670345537807521) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1014047149401 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1014047149400 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G031082P05LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2113558777177 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2113558777176 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-85464478375 : Int) * 1 < (0 : Int) * 2113558777177 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 85464478374 rfl
  have hBridge16 : q11EdgeS004G031082P05LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G031082P05LogY) = N3.frac (85464478375) (2113558777177) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-85464478375) (2113558777177))
  have hInt18 : (2113558777177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1232754320789374205812709753761259351473440455385328690714139108434518688303636170625404555241204084345145620742948552341310757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2605498714807252935812576352644468091295760862077337331891990288887134325627587277269736979106524850793623946993462948531923143906276192989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-85464478375 : Int) * (1233426870310349000780631913286539032730845806632775655212051416617000002043179669965390528394106292546586760967541718083795132 : Int) * (2605498714807252935812576352644468091295760862077337331891990288887134325627587277269736979106524850793623946993462948531923143906276192989 : Int) = (-105414184084782751715919174271912290341418788636426286551096824334851712331994284719996755812367920716799187912771763242082855496744270500 : Int) * 2113558777177 * 1232754320789374205812709753761259351473440455385328690714139108434518688303636170625404555241204084345145620742948552341310757 := rfl
  have hBridge22 : (q11EdgeS004G031082P05LogY * q11EdgeS004G031082P05LogH0) = N3.frac (-105414184084782751715919174271912290341418788636426286551096824334851712331994284719996755812367920716799187912771763242082855496744270500) (2605498714807252935812576352644468091295760862077337331891990288887134325627587277269736979106524850793623946993462948531923143906276192989) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2605498714807252935812576352644468091295760862077337331891990288887134325627587277269736979106524850793623946993462948531923143906276192989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2605498714807252935812576352644468091295760862077337331891990288887134325627587277269736979106524850793623946993462948531923143906276192989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-105414184084782751715919174271912290341418788636426286551096824334851712331994284719996755812367920716799187912771763242082855496744270500 : Int) * (2605498714807252935812576352644468091295760862077337331891990288887134325627587277269736979106524850793623946993462948531923143906276192989 : Int) = (-210828368169565503431838348543824580682837577272852573102193648669703424663988569439993511624735841433598375825543526484165710993488541000 : Int) * 1 * 2605498714807252935812576352644468091295760862077337331891990288887134325627587277269736979106524850793623946993462948531923143906276192989 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G031082P05LogY * q11EdgeS004G031082P05LogH0)) = N3.frac (-210828368169565503431838348543824580682837577272852573102193648669703424663988569439993511624735841433598375825543526484165710993488541000) (2605498714807252935812576352644468091295760862077337331891990288887134325627587277269736979106524850793623946993462948531923143906276192989) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2113558777177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (7946428106211057111495775103539954847435300902014419109953487444186220198327829579860127181455706582489659750932017049223359837493065670345537807521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (16795242871088385747249520177239707531307148169084640750055273631880850600251425906977620072337222795275354943426668340614640235675297315432472679522506353748217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (85464478375 : Int) * (151854531241347908935144779984768826542769902956274760920849282243707109317431246054274555785095868124625427299179136753082275390625 : Int) * (16795242871088385747249520177239707531307148169084640750055273631880850600251425906977620072337222795275354943426668340614640235675297315432472679522506353748217 : Int) = (12978168301421940269039150326502408205438684383807392875278218568951577724093363738954851849208056968638901636385829988284967839717864990234375 : Int) * 2113558777177 * 7946428106211057111495775103539954847435300902014419109953487444186220198327829579860127181455706582489659750932017049223359837493065670345537807521 := rfl
  have hBridge32 : ((-q11EdgeS004G031082P05LogY) * q11EdgeS004G031082P05LogP6) = N3.frac (12978168301421940269039150326502408205438684383807392875278218568951577724093363738954851849208056968638901636385829988284967839717864990234375) (16795242871088385747249520177239707531307148169084640750055273631880850600251425906977620072337222795275354943426668340614640235675297315432472679522506353748217) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2113558777177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2113558777177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4467130704581935536089329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-85464478375 : Int) * (-85464478375 : Int) * (4467130704581935536089329 : Int) = (7304177063910842640625 : Int) * 2113558777177 * 2113558777177 := rfl
  have hBridge37 : (q11EdgeS004G031082P05LogY * q11EdgeS004G031082P05LogY) = N3.frac (7304177063910842640625) (4467130704581935536089329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G031082P05LogY ^ 2) = (q11EdgeS004G031082P05LogY * q11EdgeS004G031082P05LogY) := pow_two q11EdgeS004G031082P05LogY
  have hBridge39 : (q11EdgeS004G031082P05LogY ^ 2) = N3.frac (7304177063910842640625) (4467130704581935536089329) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4467130704581935536089329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4467130704581935536089329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4467130704581935536089329 - (7304177063910842640625 : Int) * 1) * (4467130704581935536089329 : Int) = (4459826527518024693448704 : Int) * 1 * 4467130704581935536089329 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G031082P05LogY ^ 2)) = N3.frac (4459826527518024693448704) (4467130704581935536089329) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (16795242871088385747249520177239707531307148169084640750055273631880850600251425906977620072337222795275354943426668340614640235675297315432472679522506353748217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4467130704581935536089329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (16767781076062780675547728382847384682964572404357378443744736630120594405736179427767796198869966214728089600095440016743933188961512342656024830032694415982592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4459826527518024693448704 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (12978168301421940269039150326502408205438684383807392875278218568951577724093363738954851849208056968638901636385829988284967839717864990234375 : Int) * 4467130704581935536089329 * (16767781076062780675547728382847384682964572404357378443744736630120594405736179427767796198869966214728089600095440016743933188961512342656024830032694415982592 : Int) = (12978168301421940269039150326502408205438684383807392875278218568951577724093363738954851849208056968638901636385829988284967839717864990234375 : Int) * 16795242871088385747249520177239707531307148169084640750055273631880850600251425906977620072337222795275354943426668340614640235675297315432472679522506353748217 * (4459826527518024693448704 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G031082P05LogY) * q11EdgeS004G031082P05LogP6) / ((1 : Rat) - (q11EdgeS004G031082P05LogY ^ 2))) = N3.frac (12978168301421940269039150326502408205438684383807392875278218568951577724093363738954851849208056968638901636385829988284967839717864990234375) (16767781076062780675547728382847384682964572404357378443744736630120594405736179427767796198869966214728089600095440016743933188961512342656024830032694415982592) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (16767781076062780675547728382847384682964572404357378443744736630120594405736179427767796198869966214728089600095440016743933188961512342656024830032694415982592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (8383890538031390337773864191423692341482286202178689221872368315060297202868089713883898099434983107364044800047720008371966594480756171328012415016347207991296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (12978168301421940269039150326502408205438684383807392875278218568951577724093363738954851849208056968638901636385829988284967839717864990234375 : Int) * (8383890538031390337773864191423692341482286202178689221872368315060297202868089713883898099434983107364044800047720008371966594480756171328012415016347207991296 : Int) = (12978168301421940269039150326502408205438684383807392875278218568951577724093363738954851849208056968638901636385829988284967839717864990234375 : Int) * 1 * 16767781076062780675547728382847384682964572404357378443744736630120594405736179427767796198869966214728089600095440016743933188961512342656024830032694415982592 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G031082P05LogY) * q11EdgeS004G031082P05LogP6) / ((1 : Rat) - (q11EdgeS004G031082P05LogY ^ 2)))) = N3.frac (12978168301421940269039150326502408205438684383807392875278218568951577724093363738954851849208056968638901636385829988284967839717864990234375) (8383890538031390337773864191423692341482286202178689221872368315060297202868089713883898099434983107364044800047720008371966594480756171328012415016347207991296) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS004G031082P05LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS004G031082P05LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS004G031082P05LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G031082P05LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((507023574701 : Int) * 1099511627776 - (1014047149401 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS004G031082P05LogUp - q11EdgeS004G031082P05LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1014047149401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1014047149401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (1014047149401 : Int) = (1 : Int) * 1099511627776 * (1014047149401 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G031082P05LogUp - q11EdgeS004G031082P05LogDown) / q11EdgeS004G031082P05LogDown) = N3.frac (1) (1014047149401) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (2605498714807252935812576352644468091295760862077337331891990288887134325627587277269736979106524850793623946993462948531923143906276192989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (8383890538031390337773864191423692341482286202178689221872368315060297202868089713883898099434983107364044800047720008371966594480756171328012415016347207991296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (592800341072926589539566154949149963539151549648998227809157355610324044647238666638255421172170522742912258589232727864684506680457507063596837425398287433728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-210828368169565503431838348543824580682837577272852573102193648669703424663988569439993511624735841433598375825543526484165710993488541000 : Int) * 8383890538031390337773864191423692341482286202178689221872368315060297202868089713883898099434983107364044800047720008371966594480756171328012415016347207991296 - (12978168301421940269039150326502408205438684383807392875278218568951577724093363738954851849208056968638901636385829988284967839717864990234375 : Int) * 2605498714807252935812576352644468091295760862077337331891990288887134325627587277269736979106524850793623946993462948531923143906276192989) * (592800341072926589539566154949149963539151549648998227809157355610324044647238666638255421172170522742912258589232727864684506680457507063596837425398287433728 : Int) = (-47967449704926282269589487957976488441697503983537747485242916838754723146348989596747945910895524182637025440161384127011227623449549917935529562551069878875 : Int) * 2605498714807252935812576352644468091295760862077337331891990288887134325627587277269736979106524850793623946993462948531923143906276192989 * 8383890538031390337773864191423692341482286202178689221872368315060297202868089713883898099434983107364044800047720008371966594480756171328012415016347207991296 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G031082P05LogY * q11EdgeS004G031082P05LogH0)) - ((2 : Rat) * (((-q11EdgeS004G031082P05LogY) * q11EdgeS004G031082P05LogP6) / ((1 : Rat) - (q11EdgeS004G031082P05LogY ^ 2))))) = N3.frac (-47967449704926282269589487957976488441697503983537747485242916838754723146348989596747945910895524182637025440161384127011227623449549917935529562551069878875) (592800341072926589539566154949149963539151549648998227809157355610324044647238666638255421172170522742912258589232727864684506680457507063596837425398287433728) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G031082P05LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (592800341072926589539566154949149963539151549648998227809157355610324044647238666638255421172170522742912258589232727864684506680457507063596837425398287433728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (282669230019057554979117467379164678353858733009814371018007924847757360767001469916465483270726453181701783461204875881521466579655412227438372338008064000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-47967449704926282269589487957976488441697503983537747485242916838754723146348989596747945910895524182637025440161384127011227623449549917935529562551069878875 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 592800341072926589539566154949149963539151549648998227809157355610324044647238666638255421172170522742912258589232727864684506680457507063596837425398287433728) * (282669230019057554979117467379164678353858733009814371018007924847757360767001469916465483270726453181701783461204875881521466579655412227438372338008064000000000000000000000 : Int) = (173058717415212024698906566481556309880977132074050830272453037640324514770671360507083824729781730248006414306241369121328590145404079443598499915899471121668953799524654313 : Int) * 592800341072926589539566154949149963539151549648998227809157355610324044647238666638255421172170522742912258589232727864684506680457507063596837425398287433728 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G031082P05LogY * q11EdgeS004G031082P05LogH0)) - ((2 : Rat) * (((-q11EdgeS004G031082P05LogY) * q11EdgeS004G031082P05LogP6) / ((1 : Rat) - (q11EdgeS004G031082P05LogY ^ 2))))) + ((q11EdgeS004G031082P05LogK : Rat) * L2.lo)) = N3.frac (173058717415212024698906566481556309880977132074050830272453037640324514770671360507083824729781730248006414306241369121328590145404079443598499915899471121668953799524654313) (282669230019057554979117467379164678353858733009814371018007924847757360767001469916465483270726453181701783461204875881521466579655412227438372338008064000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (2605498714807252935812576352644468091295760862077337331891990288887134325627587277269736979106524850793623946993462948531923143906276192989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (8383890538031390337773864191423692341482286202178689221872368315060297202868089713883898099434983107364044800047720008371966594480756171328012415016347207991296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (58687233766219732364417049339965846390376003415250824553106578205422080420076627997187286696044881751548313600334040058603766161365293199296086905114430455939072 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-210828368169565503431838348543824580682837577272852573102193648669703424663988569439993511624735841433598375825543526484165710993488541000 : Int) * 8383890538031390337773864191423692341482286202178689221872368315060297202868089713883898099434983107364044800047720008371966594480756171328012415016347207991296 + (12978168301421940269039150326502408205438684383807392875278218568951577724093363738954851849208056968638901636385829988284967839717864990234375 : Int) * 2605498714807252935812576352644468091295760862077337331891990288887134325627587277269736979106524850793623946993462948531923143906276192989) * (58687233766219732364417049339965846390376003415250824553106578205422080420076627997187286696044881751548313600334040058603766161365293199296086905114430455939072 : Int) = (-4748777520787701762995003087932508589179948323336522124897467393733217337593490004755958507871564548713139629663179467629488625319885605886067670642446054727375 : Int) * 2605498714807252935812576352644468091295760862077337331891990288887134325627587277269736979106524850793623946993462948531923143906276192989 * 8383890538031390337773864191423692341482286202178689221872368315060297202868089713883898099434983107364044800047720008371966594480756171328012415016347207991296 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G031082P05LogY * q11EdgeS004G031082P05LogH0)) + ((2 : Rat) * (((-q11EdgeS004G031082P05LogY) * q11EdgeS004G031082P05LogP6) / ((1 : Rat) - (q11EdgeS004G031082P05LogY ^ 2))))) = N3.frac (-4748777520787701762995003087932508589179948323336522124897467393733217337593490004755958507871564548713139629663179467629488625319885605886067670642446054727375) (58687233766219732364417049339965846390376003415250824553106578205422080420076627997187286696044881751548313600334040058603766161365293199296086905114430455939072) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (58687233766219732364417049339965846390376003415250824553106578205422080420076627997187286696044881751548313600334040058603766161365293199296086905114430455939072 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1014047149401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (58687233766219732364417049339965846390376003415250824553106578205422080420076627997187286696044881751548313600334040058603766161365293199296086905114430455939072 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-4748777520787701762995003087932508589179948323336522124897467393733217337593490004755958507871564548713139629663179467629488625319885605886067670642446054727375 : Int) * 1014047149401 + (1 : Int) * 58687233766219732364417049339965846390376003415250824553106578205422080420076627997187286696044881751548313600334040058603766161365293199296086905114430455939072) * (58687233766219732364417049339965846390376003415250824553106578205422080420076627997187286696044881751548313600334040058603766161365293199296086905114430455939072 : Int) = (-4748777520729827497680134427941675444316344199836273765250778783660724105263173286656670578174547248694537689445024053661795769001269861937459241710406222225103 : Int) * 58687233766219732364417049339965846390376003415250824553106578205422080420076627997187286696044881751548313600334040058603766161365293199296086905114430455939072 * 1014047149401 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G031082P05LogY * q11EdgeS004G031082P05LogH0)) + ((2 : Rat) * (((-q11EdgeS004G031082P05LogY) * q11EdgeS004G031082P05LogP6) / ((1 : Rat) - (q11EdgeS004G031082P05LogY ^ 2))))) + ((q11EdgeS004G031082P05LogUp - q11EdgeS004G031082P05LogDown) / q11EdgeS004G031082P05LogDown)) = N3.frac (-4748777520729827497680134427941675444316344199836273765250778783660724105263173286656670578174547248694537689445024053661795769001269861937459241710406222225103) (58687233766219732364417049339965846390376003415250824553106578205422080420076627997187286696044881751548313600334040058603766161365293199296086905114430455939072) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G031082P05LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (58687233766219732364417049339965846390376003415250824553106578205422080420076627997187286696044881751548313600334040058603766161365293199296086905114430455939072 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (27984253771886697942932629270537303157032014567971622730782784559927978715933145521730082843801918864988476562659282712270625191385885810516398861462798336000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-4748777520729827497680134427941675444316344199836273765250778783660724105263173286656670578174547248694537689445024053661795769001269861937459241710406222225103 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 58687233766219732364417049339965846390376003415250824553106578205422080420076627997187286696044881751548313600334040058603766161365293199296086905114430455939072) * (27984253771886697942932629270537303157032014567971622730782784559927978715933145521730082843801918864988476562659282712270625191385885810516398861462798336000000000000000000000 : Int) = (17132813024133587132064190474008162357019286269057537992536856571839306904798716916852870946023748671311074612411549153557577672911358244568638133721698449848221195680907481573 : Int) * 58687233766219732364417049339965846390376003415250824553106578205422080420076627997187286696044881751548313600334040058603766161365293199296086905114430455939072 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G031082P05LogY * q11EdgeS004G031082P05LogH0)) + ((2 : Rat) * (((-q11EdgeS004G031082P05LogY) * q11EdgeS004G031082P05LogP6) / ((1 : Rat) - (q11EdgeS004G031082P05LogY ^ 2))))) + ((q11EdgeS004G031082P05LogUp - q11EdgeS004G031082P05LogDown) / q11EdgeS004G031082P05LogDown)) + ((q11EdgeS004G031082P05LogK : Rat) * L2.hi)) = N3.frac (17132813024133587132064190474008162357019286269057537992536856571839306904798716916852870946023748671311074612411549153557577672911358244568638133721698449848221195680907481573) (27984253771886697942932629270537303157032014567971622730782784559927978715933145521730082843801918864988476562659282712270625191385885810516398861462798336000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (282669230019057554979117467379164678353858733009814371018007924847757360767001469916465483270726453181701783461204875881521466579655412227438372338008064000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (673154527902 : Int) * 282669230019057554979117467379164678353858733009814371018007924847757360767001469916465483270726453181701783461204875881521466579655412227438372338008064000000000000000000000 ≤ (173058717415212024698906566481556309880977132074050830272453037640324514770671360507083824729781730248006414306241369121328590145404079443598499915899471121668953799524654313 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 126037655929246977247655070631585384950310907746941197042203841821851833729879139938049122059898901965701762816772069633782218501331243531312303174734209918292638730328997888 rfl
  have hInt115 : (173058717415212024698906566481556309880977132074050830272453037640324514770671360507083824729781730248006414306241369121328590145404079443598499915899471121668953799524654313 : Int) * 1099511627776 < ((673154527902 : Int)+1) * 282669230019057554979117467379164678353858733009814371018007924847757360767001469916465483270726453181701783461204875881521466579655412227438372338008064000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 156631574089810577731462396747579293403547825262873173975804083025905527037122329978416361210827551216000020644432806247739248078324168696126069163273854081707361269671002111 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G031082P05LogY * q11EdgeS004G031082P05LogH0)) - ((2 : Rat) * (((-q11EdgeS004G031082P05LogY) * q11EdgeS004G031082P05LogP6) / ((1 : Rat) - (q11EdgeS004G031082P05LogY ^ 2))))) + ((q11EdgeS004G031082P05LogK : Rat) * L2.lo))) = N3.frac (673154527902) 1099511627776 := root129_rdn_cert (673154527902 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (27984253771886697942932629270537303157032014567971622730782784559927978715933145521730082843801918864988476562659282712270625191385885810516398861462798336000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((673154527904 : Int)-1) * 27984253771886697942932629270537303157032014567971622730782784559927978715933145521730082843801918864988476562659282712270625191385885810516398861462798336000000000000000000000 < (17132813024133587132064190474008162357019286269057537992536856571839306904798716916852870946023748671311074612411549153557577672911358244568638133721698449848221195680907481573 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14836352269450259053370038454087063957223295936253502899203292989864785095115636448868553139929303076321050230785122600296619369108237140214705696659617593219605749185954971647 rfl
  have hInt119 : (17132813024133587132064190474008162357019286269057537992536856571839306904798716916852870946023748671311074612411549153557577672911358244568638133721698449848221195680907481573 : Int) * 1099511627776 ≤ (673154527904 : Int) * 27984253771886697942932629270537303157032014567971622730782784559927978715933145521730082843801918864988476562659282712270625191385885810516398861462798336000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13147901502436438889562590816450239199808718631718119831579491570063193620817509072861529703872615788667426331874160111974005822277648670301693164803180742780394250814045028352 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G031082P05LogY * q11EdgeS004G031082P05LogH0)) + ((2 : Rat) * (((-q11EdgeS004G031082P05LogY) * q11EdgeS004G031082P05LogP6) / ((1 : Rat) - (q11EdgeS004G031082P05LogY ^ 2))))) + ((q11EdgeS004G031082P05LogUp - q11EdgeS004G031082P05LogDown) / q11EdgeS004G031082P05LogDown)) + ((q11EdgeS004G031082P05LogK : Rat) * L2.hi))) = N3.frac (673154527904) 1099511627776 := root129_rup_cert (673154527904 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G031082P05LogPositive.lo = N3.frac (336577263951) (549755813888) := rfl
  have hBridge122 : q11EdgeS004G031082P05LogPositive.hi = N3.frac (21036078997) (34359738368) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (673154527902 : Int) * 549755813888 = (336577263951 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G031082P05LogY * q11EdgeS004G031082P05LogH0)) - ((2 : Rat) * (((-q11EdgeS004G031082P05LogY) * q11EdgeS004G031082P05LogP6) / ((1 : Rat) - (q11EdgeS004G031082P05LogY ^ 2))))) + ((q11EdgeS004G031082P05LogK : Rat) * L2.lo))) = q11EdgeS004G031082P05LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (673154527904 : Int) * 34359738368 = (21036078997 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G031082P05LogY * q11EdgeS004G031082P05LogH0)) + ((2 : Rat) * (((-q11EdgeS004G031082P05LogY) * q11EdgeS004G031082P05LogP6) / ((1 : Rat) - (q11EdgeS004G031082P05LogY ^ 2))))) + ((q11EdgeS004G031082P05LogUp - q11EdgeS004G031082P05LogDown) / q11EdgeS004G031082P05LogDown)) + ((q11EdgeS004G031082P05LogK : Rat) * L2.hi))) = q11EdgeS004G031082P05LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G031082P05LogValue : QI := ⟨((336577263951 : Rat) / 549755813888), ((21036078997 : Rat) / 34359738368)⟩
theorem q11EdgeS004G031082P05LogValue_exact : logI q11EdgeS004G031082P05LogArgument = q11EdgeS004G031082P05LogValue := by
  refine q11LogI082_exact q11EdgeS004G031082P05LogArgument q11EdgeS004G031082P05LogK q11EdgeS004G031082P05LogPositive q11EdgeS004G031082P05LogValue q11EdgeS004G031082P05LogK_exact q11EdgeS004G031082P05LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G031082P05LogArgument = N3.frac (18810207048773161226954804584694993650823369) (10197771071694625798943297442010110006250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (10197771071694625798943297442010110006250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10197771071694625798943297442010110006249999 rfl
  have hInt7 : (0 : Int) * 10197771071694625798943297442010110006250000 < (18810207048773161226954804584694993650823369 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18810207048773161226954804584694993650823368 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G031082P05LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G031082P05LogPositive.lo = N3.frac (336577263951) (549755813888) := rfl
  have hBridge10 : q11EdgeS004G031082P05LogPositive.hi = N3.frac (21036078997) (34359738368) := rfl
  have hBridge11 : q11EdgeS004G031082P05LogValue.lo = N3.frac (336577263951) (549755813888) := rfl
  have hBridge12 : q11EdgeS004G031082P05LogValue.hi = N3.frac (21036078997) (34359738368) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (336577263951 : Int) * 549755813888 = (336577263951 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS004G031082P05LogPositive.lo = q11EdgeS004G031082P05LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (21036078997 : Int) * 34359738368 = (21036078997 : Int) * 34359738368 := rfl
  have hBridge20 : q11EdgeS004G031082P05LogPositive.hi = q11EdgeS004G031082P05LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G031082P05AtanMagnitude : Rat := ((3117631534980459253213 : Rat) / 3015058981325000000000)
def q11EdgeS004G031082P05AtanReduced : Rat := ((3015058981325000000000 : Rat) / 3117631534980459253213)
def q11EdgeS004G031082P05AtanRatio : Rat := ((2707341320358622240361 : Rat) / 21515703083896837012852)
def q11EdgeS004G031082P05AtanDown : Rat := ((69176295343 : Rat) / 549755813888)
def q11EdgeS004G031082P05AtanUp : Rat := ((138352590687 : Rat) / 1099511627776)
def q11EdgeS004G031082P05AtanIndex : Nat := 3
theorem q11EdgeS004G031082P05AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G031082P05AtanArgument = q11EdgeS004G031082P05AtanMagnitude := by
  have hBridge1 : q11EdgeS004G031082P05AtanArgument = N3.frac (3117631534980459253213) (3015058981325000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (3015058981325000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3015058981324999999999 rfl
  have hInt5 : (0 : Int) * 3015058981325000000000 ≤ (3117631534980459253213 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3117631534980459253213 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G031082P05AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G031082P05AtanMagnitude = N3.frac (3117631534980459253213) (3015058981325000000000) := rfl
  have hInt8 : (3015058981325000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3015058981325000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3117631534980459253213 : Int) * 3015058981325000000000 = (3117631534980459253213 : Int) * 3015058981325000000000 := rfl
  have hBridge11 : q11EdgeS004G031082P05AtanArgument = q11EdgeS004G031082P05AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G031082P05AtanReduced_exact : q11AtanPArg082 q11EdgeS004G031082P05AtanMagnitude = q11EdgeS004G031082P05AtanReduced := by
  have hBridge1 : q11EdgeS004G031082P05AtanMagnitude = N3.frac (3117631534980459253213) (3015058981325000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (3015058981325000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3015058981324999999999 rfl
  have hInt5 : (1 : Int) * 3015058981325000000000 < (3117631534980459253213 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 102572553655459253212 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G031082P05AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (3015058981325000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3117631534980459253213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3117631534980459253213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 3015058981325000000000 * (3117631534980459253213 : Int) = (3015058981325000000000 : Int) * 1 * (3117631534980459253213 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G031082P05AtanMagnitude) = N3.frac (3015058981325000000000) (3117631534980459253213) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G031082P05AtanReduced = N3.frac (3015058981325000000000) (3117631534980459253213) := rfl
  have hInt14 : (3117631534980459253213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3117631534980459253213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3015058981325000000000 : Int) * 3117631534980459253213 = (3015058981325000000000 : Int) * 3117631534980459253213 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G031082P05AtanMagnitude) = q11EdgeS004G031082P05AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G031082P05AtanIndex_exact : atIdx q11EdgeS004G031082P05AtanReduced = q11EdgeS004G031082P05AtanIndex := by
  have hBridge1 : q11EdgeS004G031082P05AtanReduced = N3.frac (3015058981325000000000) (3117631534980459253213) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (3117631534980459253213 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3117631534980459253212 rfl
  have hInt12 : (1 : Int) * 3117631534980459253213 ≤ (3015058981325000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 21002840315619540746787 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G031082P05AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (3117631534980459253213 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3117631534980459253212 rfl
  have hInt24 : (3 : Int) * 3117631534980459253213 ≤ (3015058981325000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14767577245658622240361 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G031082P05AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt35 : 0 < (3117631534980459253213 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3117631534980459253212 rfl
  have hInt36 : (5 : Int) * 3117631534980459253213 ≤ (3015058981325000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8532314175697703733935 rfl
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS004G031082P05AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS004G031082P05AtanIndex]
theorem q11EdgeS004G031082P05AtanRatio_exact : (q11EdgeS004G031082P05AtanReduced - (q11EdgeS004G031082P05AtanIndex : Rat) / 4) / (1 + q11EdgeS004G031082P05AtanReduced * ((q11EdgeS004G031082P05AtanIndex : Rat) / 4)) = q11EdgeS004G031082P05AtanRatio := by
  have hBridge1 : q11EdgeS004G031082P05AtanReduced = N3.frac (3015058981325000000000) (3117631534980459253213) := rfl
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS004G031082P05AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS004G031082P05AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G031082P05AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G031082P05AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (3117631534980459253213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (12470526139921837012852 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((3015058981325000000000 : Int) * 4 - (3 : Int) * 3117631534980459253213) * (12470526139921837012852 : Int) = (2707341320358622240361 : Int) * 3117631534980459253213 * 4 := rfl
  have hBridge16 : (q11EdgeS004G031082P05AtanReduced - ((q11EdgeS004G031082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (2707341320358622240361) (12470526139921837012852) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (3117631534980459253213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3117631534980459253213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3015058981325000000000 : Int) * (3 : Int) * (3117631534980459253213 : Int) = (2261294235993750000000 : Int) * 3117631534980459253213 * 4 := rfl
  have hBridge22 : (q11EdgeS004G031082P05AtanReduced * ((q11EdgeS004G031082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (2261294235993750000000) (3117631534980459253213) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (3117631534980459253213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3117631534980459253213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 3117631534980459253213 + (2261294235993750000000 : Int) * 1) * (3117631534980459253213 : Int) = (5378925770974209253213 : Int) * 1 * 3117631534980459253213 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G031082P05AtanReduced * ((q11EdgeS004G031082P05AtanIndex : Rat) / (4 : Rat)))) = N3.frac (5378925770974209253213) (3117631534980459253213) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (12470526139921837012852 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (3117631534980459253213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (21515703083896837012852 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5378925770974209253213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (2707341320358622240361 : Int) * 3117631534980459253213 * (21515703083896837012852 : Int) = (2707341320358622240361 : Int) * 12470526139921837012852 * (5378925770974209253213 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G031082P05AtanReduced - ((q11EdgeS004G031082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G031082P05AtanReduced * ((q11EdgeS004G031082P05AtanIndex : Rat) / (4 : Rat))))) = N3.frac (2707341320358622240361) (21515703083896837012852) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G031082P05AtanRatio = N3.frac (2707341320358622240361) (21515703083896837012852) := rfl
  have hInt35 : (21515703083896837012852 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (21515703083896837012852 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (2707341320358622240361 : Int) * 21515703083896837012852 = (2707341320358622240361 : Int) * 21515703083896837012852 := rfl
  have hBridge38 : ((q11EdgeS004G031082P05AtanReduced - ((q11EdgeS004G031082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G031082P05AtanReduced * ((q11EdgeS004G031082P05AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G031082P05AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G031082P05AtanDown_exact : rdn q11EdgeS004G031082P05AtanRatio = q11EdgeS004G031082P05AtanDown := by
  have hBridge1 : q11EdgeS004G031082P05AtanRatio = N3.frac (2707341320358622240361) (21515703083896837012852) := rfl
  have hInt2 : 0 < (21515703083896837012852 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (138352590686 : Int) * 21515703083896837012852 ≤ (2707341320358622240361 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4846818486831358370664 rfl
  have hInt4 : (2707341320358622240361 : Int) * 1099511627776 < ((138352590686 : Int)+1) * 21515703083896837012852 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16668884597065478642187 rfl
  have hBridge5 : (rdn q11EdgeS004G031082P05AtanRatio) = N3.frac (138352590686) 1099511627776 := root129_rdn_cert (138352590686 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G031082P05AtanDown = N3.frac (69176295343) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (138352590686 : Int) * 549755813888 = (69176295343 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G031082P05AtanRatio) = q11EdgeS004G031082P05AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G031082P05AtanUp_exact : rup q11EdgeS004G031082P05AtanRatio = q11EdgeS004G031082P05AtanUp := by
  have hBridge1 : q11EdgeS004G031082P05AtanRatio = N3.frac (2707341320358622240361) (21515703083896837012852) := rfl
  have hInt2 : 0 < (21515703083896837012852 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((138352590687 : Int)-1) * 21515703083896837012852 < (2707341320358622240361 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4846818486831358370663 rfl
  have hInt4 : (2707341320358622240361 : Int) * 1099511627776 ≤ (138352590687 : Int) * 21515703083896837012852 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16668884597065478642188 rfl
  have hBridge5 : (rup q11EdgeS004G031082P05AtanRatio) = N3.frac (138352590687) 1099511627776 := root129_rup_cert (138352590687 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G031082P05AtanUp = N3.frac (138352590687) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (138352590687 : Int) * 1099511627776 = (138352590687 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G031082P05AtanRatio) = q11EdgeS004G031082P05AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G031082P05AtanH0 : Rat := ((8692105725355824204244630225997299916909161584964611729277224587802888447157375672966485226451535310238317706809605906277 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS004G031082P05AtanH1 : Rat := ((9546443801310549784132346705709822940993938855826404301191874518517306194211891889215279730452667 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS004G031082P05AtanH2 : Rat := ((18917899904528706113013077464789236109609291808155260921886167792848044837 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS004G031082P05AtanH3 : Rat := ((8933120017644185254544879416135883774095176694015 : Rat) / (693 * 2 ^ 156))
def q11EdgeS004G031082P05AtanH4 : Rat := ((3281477765403792559053143 : Rat) / (99 * 2 ^ 78))
def q11EdgeS004G031082P05AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G031082P05AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G031082P05AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G031082P05AtanP1 : Rat := ((4785359837381963487649 : Rat) / (1 * 2 ^ 78))
def q11EdgeS004G031082P05AtanP2 : Rat := ((22899668773228332035137836412322987775547201 : Rat) / (1 * 2 ^ 156))
def q11EdgeS004G031082P05AtanP3 : Rat := ((109583155236756758302078266111766839585436460375770238293380020449 : Rat) / (1 * 2 ^ 234))
def q11EdgeS004G031082P05AtanP4 : Rat := ((524394829923568781478895038002380337269582556083212449982074966148118553092234978934401 : Rat) / (1 * 2 ^ 312))
def q11EdgeS004G031082P05AtanP5 : Rat := ((2509417958046991504738844297873595481170564193223675539126468881383312438685842398817857249186652851544713249 : Rat) / (1 * 2 ^ 390))
def q11EdgeS004G031082P05AtanP6 : Rat := ((12008467911643130140682121516622691797319682801418199490735879289885536758932992982523398191549134621843945383203030122655658161601 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS004G031082P05AtanH6_exact : hsum (-q11EdgeS004G031082P05AtanDown ^ 2) 6 0 = q11EdgeS004G031082P05AtanH6 := by
  have hBridge1 : q11EdgeS004G031082P05AtanDown = N3.frac (69176295343) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (69176295343 : Int) * (69176295343 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4785359837381963487649 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G031082P05AtanDown * q11EdgeS004G031082P05AtanDown) = N3.frac (4785359837381963487649) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G031082P05AtanDown ^ 2) = (q11EdgeS004G031082P05AtanDown * q11EdgeS004G031082P05AtanDown) := pow_two q11EdgeS004G031082P05AtanDown
  have hBridge8 : (q11EdgeS004G031082P05AtanDown ^ 2) = N3.frac (4785359837381963487649) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G031082P05AtanDown ^ 2)) = N3.frac (-4785359837381963487649) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4785359837381963487649) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G031082P05AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G031082P05AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G031082P05AtanH5_exact : hsum (-q11EdgeS004G031082P05AtanDown ^ 2) 5 1 = q11EdgeS004G031082P05AtanH5 := by
  have hBridge1 : q11EdgeS004G031082P05AtanDown = N3.frac (69176295343) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (69176295343 : Int) * (69176295343 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4785359837381963487649 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G031082P05AtanDown * q11EdgeS004G031082P05AtanDown) = N3.frac (4785359837381963487649) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G031082P05AtanDown ^ 2) = (q11EdgeS004G031082P05AtanDown * q11EdgeS004G031082P05AtanDown) := pow_two q11EdgeS004G031082P05AtanDown
  have hBridge8 : (q11EdgeS004G031082P05AtanDown ^ 2) = N3.frac (4785359837381963487649) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G031082P05AtanDown ^ 2)) = N3.frac (-4785359837381963487649) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4785359837381963487649) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G031082P05AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G031082P05AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-4785359837381963487649 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G031082P05AtanDown ^ 2)) * q11EdgeS004G031082P05AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G031082P05AtanDown ^ 2)) * q11EdgeS004G031082P05AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G031082P05AtanDown ^ 2)) * q11EdgeS004G031082P05AtanH6)) = q11EdgeS004G031082P05AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G031082P05AtanDown ^ 2) 5 0 q11EdgeS004G031082P05AtanH6 q11EdgeS004G031082P05AtanH5 q11EdgeS004G031082P05AtanH6_exact hBridge33
private theorem root158SharedFracBridge_3f7634e81ff21f42 : q11EdgeS004G031082P05AtanH4 = N3.frac (3281477765403792559053143) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS004G031082P05AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G031082P05AtanH4_exact : hsum (-q11EdgeS004G031082P05AtanDown ^ 2) 4 2 = q11EdgeS004G031082P05AtanH4 := by
  have hBridge1 : q11EdgeS004G031082P05AtanDown = N3.frac (69176295343) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (69176295343 : Int) * (69176295343 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4785359837381963487649 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G031082P05AtanDown * q11EdgeS004G031082P05AtanDown) = N3.frac (4785359837381963487649) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G031082P05AtanDown ^ 2) = (q11EdgeS004G031082P05AtanDown * q11EdgeS004G031082P05AtanDown) := pow_two q11EdgeS004G031082P05AtanDown
  have hBridge8 : (q11EdgeS004G031082P05AtanDown ^ 2) = N3.frac (4785359837381963487649) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G031082P05AtanDown ^ 2)) = N3.frac (-4785359837381963487649) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4785359837381963487649) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G031082P05AtanH4 = N3.frac (3281477765403792559053143) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_3f7634e81ff21f42
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G031082P05AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-4785359837381963487649 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-4785359837381963487649 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G031082P05AtanDown ^ 2)) * q11EdgeS004G031082P05AtanH5) = N3.frac (-4785359837381963487649) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-4785359837381963487649 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3281477765403792559053143 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G031082P05AtanDown ^ 2)) * q11EdgeS004G031082P05AtanH5)) = N3.frac (3281477765403792559053143) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3281477765403792559053143 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3281477765403792559053143 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G031082P05AtanDown ^ 2)) * q11EdgeS004G031082P05AtanH5)) = q11EdgeS004G031082P05AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G031082P05AtanDown ^ 2) 4 1 q11EdgeS004G031082P05AtanH5 q11EdgeS004G031082P05AtanH4 q11EdgeS004G031082P05AtanH5_exact hBridge33
private theorem root158SharedFracBridge_892da8ad6fe2e66d : q11EdgeS004G031082P05AtanH3 = N3.frac (8933120017644185254544879416135883774095176694015) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS004G031082P05AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G031082P05AtanH3_exact : hsum (-q11EdgeS004G031082P05AtanDown ^ 2) 3 3 = q11EdgeS004G031082P05AtanH3 := by
  have hBridge1 : q11EdgeS004G031082P05AtanDown = N3.frac (69176295343) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (69176295343 : Int) * (69176295343 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4785359837381963487649 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G031082P05AtanDown * q11EdgeS004G031082P05AtanDown) = N3.frac (4785359837381963487649) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G031082P05AtanDown ^ 2) = (q11EdgeS004G031082P05AtanDown * q11EdgeS004G031082P05AtanDown) := pow_two q11EdgeS004G031082P05AtanDown
  have hBridge8 : (q11EdgeS004G031082P05AtanDown ^ 2) = N3.frac (4785359837381963487649) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G031082P05AtanDown ^ 2)) = N3.frac (-4785359837381963487649) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4785359837381963487649) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G031082P05AtanH3 = N3.frac (8933120017644185254544879416135883774095176694015) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_892da8ad6fe2e66d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G031082P05AtanH4 = N3.frac (3281477765403792559053143) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_3f7634e81ff21f42
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-4785359837381963487649 : Int) * (3281477765403792559053143 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-15703051905825221691488640899445344289415130807 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G031082P05AtanDown ^ 2)) * q11EdgeS004G031082P05AtanH4) = N3.frac (-15703051905825221691488640899445344289415130807) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-15703051905825221691488640899445344289415130807 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (8933120017644185254544879416135883774095176694015 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G031082P05AtanDown ^ 2)) * q11EdgeS004G031082P05AtanH4)) = N3.frac (8933120017644185254544879416135883774095176694015) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (8933120017644185254544879416135883774095176694015 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (8933120017644185254544879416135883774095176694015 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G031082P05AtanDown ^ 2)) * q11EdgeS004G031082P05AtanH4)) = q11EdgeS004G031082P05AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G031082P05AtanDown ^ 2) 3 2 q11EdgeS004G031082P05AtanH4 q11EdgeS004G031082P05AtanH3 q11EdgeS004G031082P05AtanH4_exact hBridge33
private theorem root158SharedFracBridge_45627d324620158a : q11EdgeS004G031082P05AtanH2 = N3.frac (18917899904528706113013077464789236109609291808155260921886167792848044837) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS004G031082P05AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G031082P05AtanH2_exact : hsum (-q11EdgeS004G031082P05AtanDown ^ 2) 2 4 = q11EdgeS004G031082P05AtanH2 := by
  have hBridge1 : q11EdgeS004G031082P05AtanDown = N3.frac (69176295343) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (69176295343 : Int) * (69176295343 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4785359837381963487649 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G031082P05AtanDown * q11EdgeS004G031082P05AtanDown) = N3.frac (4785359837381963487649) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G031082P05AtanDown ^ 2) = (q11EdgeS004G031082P05AtanDown * q11EdgeS004G031082P05AtanDown) := pow_two q11EdgeS004G031082P05AtanDown
  have hBridge8 : (q11EdgeS004G031082P05AtanDown ^ 2) = N3.frac (4785359837381963487649) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G031082P05AtanDown ^ 2)) = N3.frac (-4785359837381963487649) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4785359837381963487649) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G031082P05AtanH2 = N3.frac (18917899904528706113013077464789236109609291808155260921886167792848044837) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_45627d324620158a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G031082P05AtanH3 = N3.frac (8933120017644185254544879416135883774095176694015) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_892da8ad6fe2e66d
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-4785359837381963487649 : Int) * (8933120017644185254544879416135883774095176694015 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-42748193754947341151213157088535688917036452540210121804869871104720735 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G031082P05AtanDown ^ 2)) * q11EdgeS004G031082P05AtanH3) = N3.frac (-42748193754947341151213157088535688917036452540210121804869871104720735) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-42748193754947341151213157088535688917036452540210121804869871104720735 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (18917899904528706113013077464789236109609291808155260921886167792848044837 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G031082P05AtanDown ^ 2)) * q11EdgeS004G031082P05AtanH3)) = N3.frac (18917899904528706113013077464789236109609291808155260921886167792848044837) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (18917899904528706113013077464789236109609291808155260921886167792848044837 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (18917899904528706113013077464789236109609291808155260921886167792848044837 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G031082P05AtanDown ^ 2)) * q11EdgeS004G031082P05AtanH3)) = q11EdgeS004G031082P05AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G031082P05AtanDown ^ 2) 2 3 q11EdgeS004G031082P05AtanH3 q11EdgeS004G031082P05AtanH2 q11EdgeS004G031082P05AtanH3_exact hBridge33
private theorem root158SharedFracBridge_3ef7f519db5b5c5b : q11EdgeS004G031082P05AtanH1 = N3.frac (9546443801310549784132346705709822940993938855826404301191874518517306194211891889215279730452667) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS004G031082P05AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G031082P05AtanH1_exact : hsum (-q11EdgeS004G031082P05AtanDown ^ 2) 1 5 = q11EdgeS004G031082P05AtanH1 := by
  have hBridge1 : q11EdgeS004G031082P05AtanDown = N3.frac (69176295343) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (69176295343 : Int) * (69176295343 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4785359837381963487649 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G031082P05AtanDown * q11EdgeS004G031082P05AtanDown) = N3.frac (4785359837381963487649) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G031082P05AtanDown ^ 2) = (q11EdgeS004G031082P05AtanDown * q11EdgeS004G031082P05AtanDown) := pow_two q11EdgeS004G031082P05AtanDown
  have hBridge8 : (q11EdgeS004G031082P05AtanDown ^ 2) = N3.frac (4785359837381963487649) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G031082P05AtanDown ^ 2)) = N3.frac (-4785359837381963487649) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4785359837381963487649) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G031082P05AtanH1 = N3.frac (9546443801310549784132346705709822940993938855826404301191874518517306194211891889215279730452667) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_3ef7f519db5b5c5b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G031082P05AtanH2 = N3.frac (18917899904528706113013077464789236109609291808155260921886167792848044837) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_45627d324620158a
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-4785359837381963487649 : Int) * (18917899904528706113013077464789236109609291808155260921886167792848044837 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-90528958410743751673317632672336013561231938399900188217629610524349209212482467333631247718213 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G031082P05AtanDown ^ 2)) * q11EdgeS004G031082P05AtanH2) = N3.frac (-90528958410743751673317632672336013561231938399900188217629610524349209212482467333631247718213) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-90528958410743751673317632672336013561231938399900188217629610524349209212482467333631247718213 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9546443801310549784132346705709822940993938855826404301191874518517306194211891889215279730452667 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G031082P05AtanDown ^ 2)) * q11EdgeS004G031082P05AtanH2)) = N3.frac (9546443801310549784132346705709822940993938855826404301191874518517306194211891889215279730452667) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9546443801310549784132346705709822940993938855826404301191874518517306194211891889215279730452667 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9546443801310549784132346705709822940993938855826404301191874518517306194211891889215279730452667 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G031082P05AtanDown ^ 2)) * q11EdgeS004G031082P05AtanH2)) = q11EdgeS004G031082P05AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G031082P05AtanDown ^ 2) 1 4 q11EdgeS004G031082P05AtanH2 q11EdgeS004G031082P05AtanH1 q11EdgeS004G031082P05AtanH2_exact hBridge33
private theorem root158SharedFracBridge_ad356ab25a9a509d : q11EdgeS004G031082P05AtanH0 = N3.frac (8692105725355824204244630225997299916909161584964611729277224587802888447157375672966485226451535310238317706809605906277) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS004G031082P05AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G031082P05AtanH0_exact : hsum (-q11EdgeS004G031082P05AtanDown ^ 2) 0 6 = q11EdgeS004G031082P05AtanH0 := by
  have hBridge1 : q11EdgeS004G031082P05AtanDown = N3.frac (69176295343) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (69176295343 : Int) * (69176295343 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4785359837381963487649 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G031082P05AtanDown * q11EdgeS004G031082P05AtanDown) = N3.frac (4785359837381963487649) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G031082P05AtanDown ^ 2) = (q11EdgeS004G031082P05AtanDown * q11EdgeS004G031082P05AtanDown) := pow_two q11EdgeS004G031082P05AtanDown
  have hBridge8 : (q11EdgeS004G031082P05AtanDown ^ 2) = N3.frac (4785359837381963487649) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G031082P05AtanDown ^ 2)) = N3.frac (-4785359837381963487649) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4785359837381963487649) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G031082P05AtanH0 = N3.frac (8692105725355824204244630225997299916909161584964611729277224587802888447157375672966485226451535310238317706809605906277) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_ad356ab25a9a509d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G031082P05AtanH1 = N3.frac (9546443801310549784132346705709822940993938855826404301191874518517306194211891889215279730452667) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_3ef7f519db5b5c5b
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-4785359837381963487649 : Int) * (9546443801310549784132346705709822940993938855826404301191874518517306194211891889215279730452667 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-45683168756615505870369706610547880505321395653805723806988957522642812889845752220742458231743582266960116320833609883 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G031082P05AtanDown ^ 2)) * q11EdgeS004G031082P05AtanH1) = N3.frac (-45683168756615505870369706610547880505321395653805723806988957522642812889845752220742458231743582266960116320833609883) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-45683168756615505870369706610547880505321395653805723806988957522642812889845752220742458231743582266960116320833609883 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8692105725355824204244630225997299916909161584964611729277224587802888447157375672966485226451535310238317706809605906277 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G031082P05AtanDown ^ 2)) * q11EdgeS004G031082P05AtanH1)) = N3.frac (8692105725355824204244630225997299916909161584964611729277224587802888447157375672966485226451535310238317706809605906277) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8692105725355824204244630225997299916909161584964611729277224587802888447157375672966485226451535310238317706809605906277 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8692105725355824204244630225997299916909161584964611729277224587802888447157375672966485226451535310238317706809605906277 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G031082P05AtanDown ^ 2)) * q11EdgeS004G031082P05AtanH1)) = q11EdgeS004G031082P05AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G031082P05AtanDown ^ 2) 0 5 q11EdgeS004G031082P05AtanH1 q11EdgeS004G031082P05AtanH0 q11EdgeS004G031082P05AtanH1_exact hBridge33
theorem q11EdgeS004G031082P05AtanP0_exact : (q11EdgeS004G031082P05AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G031082P05AtanP0 := by
  have hBridge1 : q11EdgeS004G031082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G031082P05AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_daf2a13327157bb1 : q11EdgeS004G031082P05AtanP1 = N3.frac (4785359837381963487649) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS004G031082P05AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G031082P05AtanP1_exact : (q11EdgeS004G031082P05AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G031082P05AtanP1 := by
  have hBridge1 : q11EdgeS004G031082P05AtanP1 = N3.frac (4785359837381963487649) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_daf2a13327157bb1
  have hBridge2 : q11EdgeS004G031082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G031082P05AtanDown = N3.frac (69176295343) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (69176295343 : Int) * (69176295343 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4785359837381963487649 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G031082P05AtanDown * q11EdgeS004G031082P05AtanDown) = N3.frac (4785359837381963487649) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G031082P05AtanDown ^ 2) = (q11EdgeS004G031082P05AtanDown * q11EdgeS004G031082P05AtanDown) := pow_two q11EdgeS004G031082P05AtanDown
  have hBridge10 : (q11EdgeS004G031082P05AtanDown ^ 2) = N3.frac (4785359837381963487649) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (4785359837381963487649 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4785359837381963487649 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G031082P05AtanP0 * (q11EdgeS004G031082P05AtanDown ^ 2)) = N3.frac (4785359837381963487649) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4785359837381963487649 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (4785359837381963487649 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G031082P05AtanP0 * (q11EdgeS004G031082P05AtanDown ^ 2)) = q11EdgeS004G031082P05AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G031082P05AtanDown ^ 2) 0 q11EdgeS004G031082P05AtanP0 q11EdgeS004G031082P05AtanP1 q11EdgeS004G031082P05AtanP0_exact hBridge19
private theorem root158SharedFracBridge_573d324cf168b3ea : q11EdgeS004G031082P05AtanP2 = N3.frac (22899668773228332035137836412322987775547201) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS004G031082P05AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G031082P05AtanP2_exact : (q11EdgeS004G031082P05AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G031082P05AtanP2 := by
  have hBridge1 : q11EdgeS004G031082P05AtanP2 = N3.frac (22899668773228332035137836412322987775547201) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_573d324cf168b3ea
  have hBridge2 : q11EdgeS004G031082P05AtanP1 = N3.frac (4785359837381963487649) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_daf2a13327157bb1
  have hBridge3 : q11EdgeS004G031082P05AtanDown = N3.frac (69176295343) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (69176295343 : Int) * (69176295343 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4785359837381963487649 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G031082P05AtanDown * q11EdgeS004G031082P05AtanDown) = N3.frac (4785359837381963487649) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G031082P05AtanDown ^ 2) = (q11EdgeS004G031082P05AtanDown * q11EdgeS004G031082P05AtanDown) := pow_two q11EdgeS004G031082P05AtanDown
  have hBridge10 : (q11EdgeS004G031082P05AtanDown ^ 2) = N3.frac (4785359837381963487649) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4785359837381963487649 : Int) * (4785359837381963487649 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (22899668773228332035137836412322987775547201 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G031082P05AtanP1 * (q11EdgeS004G031082P05AtanDown ^ 2)) = N3.frac (22899668773228332035137836412322987775547201) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (22899668773228332035137836412322987775547201 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (22899668773228332035137836412322987775547201 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G031082P05AtanP1 * (q11EdgeS004G031082P05AtanDown ^ 2)) = q11EdgeS004G031082P05AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G031082P05AtanDown ^ 2) 1 q11EdgeS004G031082P05AtanP1 q11EdgeS004G031082P05AtanP2 q11EdgeS004G031082P05AtanP1_exact hBridge19
private theorem root158SharedFracBridge_7d80f59452f84d61 : q11EdgeS004G031082P05AtanP3 = N3.frac (109583155236756758302078266111766839585436460375770238293380020449) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS004G031082P05AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G031082P05AtanP3_exact : (q11EdgeS004G031082P05AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G031082P05AtanP3 := by
  have hBridge1 : q11EdgeS004G031082P05AtanP3 = N3.frac (109583155236756758302078266111766839585436460375770238293380020449) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_7d80f59452f84d61
  have hBridge2 : q11EdgeS004G031082P05AtanP2 = N3.frac (22899668773228332035137836412322987775547201) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_573d324cf168b3ea
  have hBridge3 : q11EdgeS004G031082P05AtanDown = N3.frac (69176295343) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (69176295343 : Int) * (69176295343 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4785359837381963487649 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G031082P05AtanDown * q11EdgeS004G031082P05AtanDown) = N3.frac (4785359837381963487649) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G031082P05AtanDown ^ 2) = (q11EdgeS004G031082P05AtanDown * q11EdgeS004G031082P05AtanDown) := pow_two q11EdgeS004G031082P05AtanDown
  have hBridge10 : (q11EdgeS004G031082P05AtanDown ^ 2) = N3.frac (4785359837381963487649) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (22899668773228332035137836412322987775547201 : Int) * (4785359837381963487649 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (109583155236756758302078266111766839585436460375770238293380020449 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G031082P05AtanP2 * (q11EdgeS004G031082P05AtanDown ^ 2)) = N3.frac (109583155236756758302078266111766839585436460375770238293380020449) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (109583155236756758302078266111766839585436460375770238293380020449 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (109583155236756758302078266111766839585436460375770238293380020449 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G031082P05AtanP2 * (q11EdgeS004G031082P05AtanDown ^ 2)) = q11EdgeS004G031082P05AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G031082P05AtanDown ^ 2) 2 q11EdgeS004G031082P05AtanP2 q11EdgeS004G031082P05AtanP3 q11EdgeS004G031082P05AtanP2_exact hBridge19
private theorem root158SharedFracBridge_edc69cff7ca5baad : q11EdgeS004G031082P05AtanP4 = N3.frac (524394829923568781478895038002380337269582556083212449982074966148118553092234978934401) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS004G031082P05AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G031082P05AtanP4_exact : (q11EdgeS004G031082P05AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G031082P05AtanP4 := by
  have hBridge1 : q11EdgeS004G031082P05AtanP4 = N3.frac (524394829923568781478895038002380337269582556083212449982074966148118553092234978934401) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_edc69cff7ca5baad
  have hBridge2 : q11EdgeS004G031082P05AtanP3 = N3.frac (109583155236756758302078266111766839585436460375770238293380020449) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_7d80f59452f84d61
  have hBridge3 : q11EdgeS004G031082P05AtanDown = N3.frac (69176295343) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (69176295343 : Int) * (69176295343 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4785359837381963487649 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G031082P05AtanDown * q11EdgeS004G031082P05AtanDown) = N3.frac (4785359837381963487649) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G031082P05AtanDown ^ 2) = (q11EdgeS004G031082P05AtanDown * q11EdgeS004G031082P05AtanDown) := pow_two q11EdgeS004G031082P05AtanDown
  have hBridge10 : (q11EdgeS004G031082P05AtanDown ^ 2) = N3.frac (4785359837381963487649) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (109583155236756758302078266111766839585436460375770238293380020449 : Int) * (4785359837381963487649 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (524394829923568781478895038002380337269582556083212449982074966148118553092234978934401 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G031082P05AtanP3 * (q11EdgeS004G031082P05AtanDown ^ 2)) = N3.frac (524394829923568781478895038002380337269582556083212449982074966148118553092234978934401) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (524394829923568781478895038002380337269582556083212449982074966148118553092234978934401 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (524394829923568781478895038002380337269582556083212449982074966148118553092234978934401 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G031082P05AtanP3 * (q11EdgeS004G031082P05AtanDown ^ 2)) = q11EdgeS004G031082P05AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G031082P05AtanDown ^ 2) 3 q11EdgeS004G031082P05AtanP3 q11EdgeS004G031082P05AtanP4 q11EdgeS004G031082P05AtanP3_exact hBridge19
private theorem root158SharedFracBridge_4bb0d7e9f02ecb75 : q11EdgeS004G031082P05AtanP5 = N3.frac (2509417958046991504738844297873595481170564193223675539126468881383312438685842398817857249186652851544713249) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS004G031082P05AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G031082P05AtanP5_exact : (q11EdgeS004G031082P05AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G031082P05AtanP5 := by
  have hBridge1 : q11EdgeS004G031082P05AtanP5 = N3.frac (2509417958046991504738844297873595481170564193223675539126468881383312438685842398817857249186652851544713249) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_4bb0d7e9f02ecb75
  have hBridge2 : q11EdgeS004G031082P05AtanP4 = N3.frac (524394829923568781478895038002380337269582556083212449982074966148118553092234978934401) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_edc69cff7ca5baad
  have hBridge3 : q11EdgeS004G031082P05AtanDown = N3.frac (69176295343) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (69176295343 : Int) * (69176295343 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4785359837381963487649 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G031082P05AtanDown * q11EdgeS004G031082P05AtanDown) = N3.frac (4785359837381963487649) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G031082P05AtanDown ^ 2) = (q11EdgeS004G031082P05AtanDown * q11EdgeS004G031082P05AtanDown) := pow_two q11EdgeS004G031082P05AtanDown
  have hBridge10 : (q11EdgeS004G031082P05AtanDown ^ 2) = N3.frac (4785359837381963487649) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (524394829923568781478895038002380337269582556083212449982074966148118553092234978934401 : Int) * (4785359837381963487649 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (2509417958046991504738844297873595481170564193223675539126468881383312438685842398817857249186652851544713249 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G031082P05AtanP4 * (q11EdgeS004G031082P05AtanDown ^ 2)) = N3.frac (2509417958046991504738844297873595481170564193223675539126468881383312438685842398817857249186652851544713249) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2509417958046991504738844297873595481170564193223675539126468881383312438685842398817857249186652851544713249 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (2509417958046991504738844297873595481170564193223675539126468881383312438685842398817857249186652851544713249 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G031082P05AtanP4 * (q11EdgeS004G031082P05AtanDown ^ 2)) = q11EdgeS004G031082P05AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G031082P05AtanDown ^ 2) 4 q11EdgeS004G031082P05AtanP4 q11EdgeS004G031082P05AtanP5 q11EdgeS004G031082P05AtanP4_exact hBridge19
private theorem root158SharedFracBridge_920a2a2579acbae8 : q11EdgeS004G031082P05AtanP6 = N3.frac (12008467911643130140682121516622691797319682801418199490735879289885536758932992982523398191549134621843945383203030122655658161601) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS004G031082P05AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G031082P05AtanP6_exact : (q11EdgeS004G031082P05AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G031082P05AtanP6 := by
  have hBridge1 : q11EdgeS004G031082P05AtanP6 = N3.frac (12008467911643130140682121516622691797319682801418199490735879289885536758932992982523398191549134621843945383203030122655658161601) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_920a2a2579acbae8
  have hBridge2 : q11EdgeS004G031082P05AtanP5 = N3.frac (2509417958046991504738844297873595481170564193223675539126468881383312438685842398817857249186652851544713249) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_4bb0d7e9f02ecb75
  have hBridge3 : q11EdgeS004G031082P05AtanDown = N3.frac (69176295343) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (69176295343 : Int) * (69176295343 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4785359837381963487649 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G031082P05AtanDown * q11EdgeS004G031082P05AtanDown) = N3.frac (4785359837381963487649) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G031082P05AtanDown ^ 2) = (q11EdgeS004G031082P05AtanDown * q11EdgeS004G031082P05AtanDown) := pow_two q11EdgeS004G031082P05AtanDown
  have hBridge10 : (q11EdgeS004G031082P05AtanDown ^ 2) = N3.frac (4785359837381963487649) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2509417958046991504738844297873595481170564193223675539126468881383312438685842398817857249186652851544713249 : Int) * (4785359837381963487649 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (12008467911643130140682121516622691797319682801418199490735879289885536758932992982523398191549134621843945383203030122655658161601 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G031082P05AtanP5 * (q11EdgeS004G031082P05AtanDown ^ 2)) = N3.frac (12008467911643130140682121516622691797319682801418199490735879289885536758932992982523398191549134621843945383203030122655658161601) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (12008467911643130140682121516622691797319682801418199490735879289885536758932992982523398191549134621843945383203030122655658161601 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (12008467911643130140682121516622691797319682801418199490735879289885536758932992982523398191549134621843945383203030122655658161601 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G031082P05AtanP5 * (q11EdgeS004G031082P05AtanDown ^ 2)) = q11EdgeS004G031082P05AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G031082P05AtanDown ^ 2) 5 q11EdgeS004G031082P05AtanP5 q11EdgeS004G031082P05AtanP6 q11EdgeS004G031082P05AtanP5_exact hBridge19
def q11EdgeS004G031082P05AtanSeries : QI := ⟨((2362464626193326315647567424261075410963521695069439339143527449925455082623566985391114580146498679488378151737631359653606861828328770692222505390370486297 : Rat) / (45045 * 2 ^ 507)), ((2362464626216248501040781714828344104396867605336574905328723780997936579450913460439756560480900166055434498296061971501742153160417532510202512905454979047 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS004G031082P05AtanShifted : QI := ⟨((1383556104983553412693672807202900659270592576352587557160051381635296360903661608363100784969518495798271653543382513584405209910775775598899083121672034180258863025087177 : Rat) / (4295825958251953125 * 2 ^ 507)), ((1383556104985739442644013829236463505681514928084223248256651051770400994050706520423567164586480900328665264490606140388878093873403575832072654899415039638504251007573303 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS004G031082P05AtanPositive : QI := ⟨((1443759932423989186503077067719761891892878725960201380391759876778502467153480693029631803638603004882110715245459911174870589654395752220552317265943229910260997983167177 : Rat) / (4295825958251953125 * 2 ^ 507)), ((1443759932426175216462417716214059705987806456713663194767876065527133092331914451505862974933974135323436754251083217713160715480214833178738718103812541980450183788240183 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS004G031082P05AtanValue : QI := ⟨((881942623031 : Rat) / 1099511627776), ((440971311517 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_00a395b92b617572 : q11EdgeS004G031082P05AtanSeries.lo = N3.frac (2362464626193326315647567424261075410963521695069439339143527449925455082623566985391114580146498679488378151737631359653606861828328770692222505390370486297) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G031082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3ef0dba06a5e2365 : q11EdgeS004G031082P05AtanSeries.hi = N3.frac (2362464626216248501040781714828344104396867605336574905328723780997936579450913460439756560480900166055434498296061971501742153160417532510202512905454979047) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G031082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G031082P05AtanSeries_exact : atser q11EdgeS004G031082P05AtanRatio = q11EdgeS004G031082P05AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G031082P05AtanRatio q11EdgeS004G031082P05AtanDown q11EdgeS004G031082P05AtanUp q11EdgeS004G031082P05AtanH0 q11EdgeS004G031082P05AtanP6 q11EdgeS004G031082P05AtanSeries
    q11EdgeS004G031082P05AtanDown_exact q11EdgeS004G031082P05AtanUp_exact q11EdgeS004G031082P05AtanH0_exact q11EdgeS004G031082P05AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G031082P05AtanDown = N3.frac (69176295343) (549755813888) := rfl
  have hBridge5 : q11EdgeS004G031082P05AtanUp = N3.frac (138352590687) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G031082P05AtanH0 = N3.frac (8692105725355824204244630225997299916909161584964611729277224587802888447157375672966485226451535310238317706809605906277) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_ad356ab25a9a509d
  have hBridge7 : q11EdgeS004G031082P05AtanP6 = N3.frac (12008467911643130140682121516622691797319682801418199490735879289885536758932992982523398191549134621843945383203030122655658161601) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_920a2a2579acbae8
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (69176295343 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 69176295343 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G031082P05AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (69176295343 : Int) * (8692105725355824204244630225997299916909161584964611729277224587802888447157375672966485226451535310238317706809605906277 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (601287672809795738918014494735414055772657521504021969187803248009194046689041268353932962965657642496838997401727780442054929568011 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G031082P05AtanDown * q11EdgeS004G031082P05AtanH0) = N3.frac (601287672809795738918014494735414055772657521504021969187803248009194046689041268353932962965657642496838997401727780442054929568011) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (69176295343 : Int) * (12008467911643130140682121516622691797319682801418199490735879289885536758932992982523398191549134621843945383203030122655658161601 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (830701322872763599028811577513706411667049873257982987226437378163919003500031716105985030706595023296743385084814123097353324476959197724143 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G031082P05AtanDown * q11EdgeS004G031082P05AtanP6) = N3.frac (830701322872763599028811577513706411667049873257982987226437378163919003500031716105985030706595023296743385084814123097353324476959197724143) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (830701322872763599028811577513706411667049873257982987226437378163919003500031716105985030706595023296743385084814123097353324476959197724143 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (830701322872763599028811577513706411667049873257982987226437378163919003500031716105985030706595023296743385084814123097353324476959197724143 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G031082P05AtanDown * q11EdgeS004G031082P05AtanP6) / (13 : Rat)) = N3.frac (830701322872763599028811577513706411667049873257982987226437378163919003500031716105985030706595023296743385084814123097353324476959197724143) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((601287672809795738918014494735414055772657521504021969187803248009194046689041268353932962965657642496838997401727780442054929568011 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (830701322872763599028811577513706411667049873257982987226437378163919003500031716105985030706595023296743385084814123097353324476959197724143 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (2362464626193326315647567424261075410963521695069439339143527449925455082623566985391114580146498679488378151737631359653606861828328770692222505390370486297 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G031082P05AtanDown * q11EdgeS004G031082P05AtanH0) - ((q11EdgeS004G031082P05AtanDown * q11EdgeS004G031082P05AtanP6) / (13 : Rat))) = N3.frac (2362464626193326315647567424261075410963521695069439339143527449925455082623566985391114580146498679488378151737631359653606861828328770692222505390370486297) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((601287672809795738918014494735414055772657521504021969187803248009194046689041268353932962965657642496838997401727780442054929568011 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (830701322872763599028811577513706411667049873257982987226437378163919003500031716105985030706595023296743385084814123097353324476959197724143 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (2362464626199083075815075676002345075195691680502291994765205272026934293654242944085369799939113155751174855249077791312244623701393429230847832630598797287 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G031082P05AtanDown * q11EdgeS004G031082P05AtanH0) + ((q11EdgeS004G031082P05AtanDown * q11EdgeS004G031082P05AtanP6) / (13 : Rat))) = N3.frac (2362464626199083075815075676002345075195691680502291994765205272026934293654242944085369799939113155751174855249077791312244623701393429230847832630598797287) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((138352590687 : Int) * 549755813888 - (69176295343 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS004G031082P05AtanUp - q11EdgeS004G031082P05AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((2362464626199083075815075676002345075195691680502291994765205272026934293654242944085369799939113155751174855249077791312244623701393429230847832630598797287 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (2362464626216248501040781714828344104396867605336574905328723780997936579450913460439756560480900166055434498296061971501742153160417532510202512905454979047 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G031082P05AtanDown * q11EdgeS004G031082P05AtanH0) + ((q11EdgeS004G031082P05AtanDown * q11EdgeS004G031082P05AtanP6) / (13 : Rat))) + (q11EdgeS004G031082P05AtanUp - q11EdgeS004G031082P05AtanDown)) = N3.frac (2362464626216248501040781714828344104396867605336574905328723780997936579450913460439756560480900166055434498296061971501742153160417532510202512905454979047) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G031082P05AtanSeries.lo = N3.frac (2362464626193326315647567424261075410963521695069439339143527449925455082623566985391114580146498679488378151737631359653606861828328770692222505390370486297) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_00a395b92b617572
  have hBridge52 : q11EdgeS004G031082P05AtanSeries.hi = N3.frac (2362464626216248501040781714828344104396867605336574905328723780997936579450913460439756560480900166055434498296061971501742153160417532510202512905454979047) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3ef0dba06a5e2365
  have hInt53 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (2362464626193326315647567424261075410963521695069439339143527449925455082623566985391114580146498679488378151737631359653606861828328770692222505390370486297 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (2362464626193326315647567424261075410963521695069439339143527449925455082623566985391114580146498679488378151737631359653606861828328770692222505390370486297 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G031082P05AtanDown * q11EdgeS004G031082P05AtanH0) - ((q11EdgeS004G031082P05AtanDown * q11EdgeS004G031082P05AtanP6) / (13 : Rat))) = q11EdgeS004G031082P05AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (2362464626216248501040781714828344104396867605336574905328723780997936579450913460439756560480900166055434498296061971501742153160417532510202512905454979047 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (2362464626216248501040781714828344104396867605336574905328723780997936579450913460439756560480900166055434498296061971501742153160417532510202512905454979047 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G031082P05AtanDown * q11EdgeS004G031082P05AtanH0) + ((q11EdgeS004G031082P05AtanDown * q11EdgeS004G031082P05AtanP6) / (13 : Rat))) + (q11EdgeS004G031082P05AtanUp - q11EdgeS004G031082P05AtanDown)) = q11EdgeS004G031082P05AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_7b0b54bc77d5f8d3 : q11EdgeS004G031082P05AtanShifted.lo = N3.frac (1383556104983553412693672807202900659270592576352587557160051381635296360903661608363100784969518495798271653543382513584405209910775775598899083121672034180258863025087177) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G031082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3d41f498dc4bbbc4 : q11EdgeS004G031082P05AtanShifted.hi = N3.frac (1383556104985739442644013829236463505681514928084223248256651051770400994050706520423567164586480900328665264490606140388878093873403575832072654899415039638504251007573303) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G031082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G031082P05AtanShifted_exact : atanS q11EdgeS004G031082P05AtanReduced = q11EdgeS004G031082P05AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G031082P05AtanReduced q11EdgeS004G031082P05AtanRatio q11EdgeS004G031082P05AtanIndex q11EdgeS004G031082P05AtanSeries q11EdgeS004G031082P05AtanShifted
    q11EdgeS004G031082P05AtanIndex_exact q11EdgeS004G031082P05AtanRatio_exact q11EdgeS004G031082P05AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G031082P05AtanSeries.lo = N3.frac (2362464626193326315647567424261075410963521695069439339143527449925455082623566985391114580146498679488378151737631359653606861828328770692222505390370486297) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_00a395b92b617572
  have hBridge9 : q11EdgeS004G031082P05AtanSeries.hi = N3.frac (2362464626216248501040781714828344104396867605336574905328723780997936579450913460439756560480900166055434498296061971501742153160417532510202512905454979047) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3ef0dba06a5e2365
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((643501108793284386802 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (2362464626193326315647567424261075410963521695069439339143527449925455082623566985391114580146498679488378151737631359653606861828328770692222505390370486297 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (1383556104983553412693672807202900659270592576352587557160051381635296360903661608363100784969518495798271653543382513584405209910775775598899083121672034180258863025087177 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS004G031082P05AtanSeries.lo) = N3.frac (1383556104983553412693672807202900659270592576352587557160051381635296360903661608363100784969518495798271653543382513584405209910775775598899083121672034180258863025087177) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((643501108793284386803 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (2362464626216248501040781714828344104396867605336574905328723780997936579450913460439756560480900166055434498296061971501742153160417532510202512905454979047 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (1383556104985739442644013829236463505681514928084223248256651051770400994050706520423567164586480900328665264490606140388878093873403575832072654899415039638504251007573303 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS004G031082P05AtanSeries.hi) = N3.frac (1383556104985739442644013829236463505681514928084223248256651051770400994050706520423567164586480900328665264490606140388878093873403575832072654899415039638504251007573303) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G031082P05AtanShifted.lo = N3.frac (1383556104983553412693672807202900659270592576352587557160051381635296360903661608363100784969518495798271653543382513584405209910775775598899083121672034180258863025087177) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7b0b54bc77d5f8d3
  have hBridge21 : q11EdgeS004G031082P05AtanShifted.hi = N3.frac (1383556104985739442644013829236463505681514928084223248256651051770400994050706520423567164586480900328665264490606140388878093873403575832072654899415039638504251007573303) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3d41f498dc4bbbc4
  have hInt22 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (1383556104983553412693672807202900659270592576352587557160051381635296360903661608363100784969518495798271653543382513584405209910775775598899083121672034180258863025087177 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (1383556104983553412693672807202900659270592576352587557160051381635296360903661608363100784969518495798271653543382513584405209910775775598899083121672034180258863025087177 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS004G031082P05AtanSeries.lo) = q11EdgeS004G031082P05AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (1383556104985739442644013829236463505681514928084223248256651051770400994050706520423567164586480900328665264490606140388878093873403575832072654899415039638504251007573303 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (1383556104985739442644013829236463505681514928084223248256651051770400994050706520423567164586480900328665264490606140388878093873403575832072654899415039638504251007573303 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS004G031082P05AtanSeries.hi) = q11EdgeS004G031082P05AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G031082P05AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_09e1d11434ca390a : q11EdgeS004G031082P05AtanPositive.lo = N3.frac (1443759932423989186503077067719761891892878725960201380391759876778502467153480693029631803638603004882110715245459911174870589654395752220552317265943229910260997983167177) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G031082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4874a114e24e56df : q11EdgeS004G031082P05AtanPositive.hi = N3.frac (1443759932426175216462417716214059705987806456713663194767876065527133092331914451505862974933974135323436754251083217713160715480214833178738718103812541980450183788240183) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G031082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G031082P05AtanPositive_exact : atanP q11EdgeS004G031082P05AtanMagnitude = q11EdgeS004G031082P05AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G031082P05AtanMagnitude q11EdgeS004G031082P05AtanReduced q11EdgeS004G031082P05AtanShifted q11EdgeS004G031082P05AtanPositive
    q11EdgeS004G031082P05AtanReduced_exact q11EdgeS004G031082P05AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G031082P05AtanMagnitude = N3.frac (3117631534980459253213) (3015058981325000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (3015058981325000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3015058981324999999999 rfl
  have hInt7 : (1 : Int) * 3015058981325000000000 < (3117631534980459253213 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 102572553655459253212 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G031082P05AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G031082P05AtanShifted.lo = N3.frac (1383556104983553412693672807202900659270592576352587557160051381635296360903661608363100784969518495798271653543382513584405209910775775598899083121672034180258863025087177) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7b0b54bc77d5f8d3
  have hBridge24 : q11EdgeS004G031082P05AtanShifted.hi = N3.frac (1383556104985739442644013829236463505681514928084223248256651051770400994050706520423567164586480900328665264490606140388878093873403575832072654899415039638504251007573303) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3d41f498dc4bbbc4
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) - (1383556104985739442644013829236463505681514928084223248256651051770400994050706520423567164586480900328665264490606140388878093873403575832072654899415039638504251007573303 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (1443759932423989186503077067719761891892878725960201380391759876778502467153480693029631803638603004882110715245459911174870589654395752220552317265943229910260997983167177 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G031082P05AtanShifted.hi) = N3.frac (1443759932423989186503077067719761891892878725960201380391759876778502467153480693029631803638603004882110715245459911174870589654395752220552317265943229910260997983167177) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) - (1383556104983553412693672807202900659270592576352587557160051381635296360903661608363100784969518495798271653543382513584405209910775775598899083121672034180258863025087177 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (1443759932426175216462417716214059705987806456713663194767876065527133092331914451505862974933974135323436754251083217713160715480214833178738718103812541980450183788240183 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G031082P05AtanShifted.lo) = N3.frac (1443759932426175216462417716214059705987806456713663194767876065527133092331914451505862974933974135323436754251083217713160715480214833178738718103812541980450183788240183) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G031082P05AtanPositive.lo = N3.frac (1443759932423989186503077067719761891892878725960201380391759876778502467153480693029631803638603004882110715245459911174870589654395752220552317265943229910260997983167177) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_09e1d11434ca390a
  have hBridge46 : q11EdgeS004G031082P05AtanPositive.hi = N3.frac (1443759932426175216462417716214059705987806456713663194767876065527133092331914451505862974933974135323436754251083217713160715480214833178738718103812541980450183788240183) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_4874a114e24e56df
  have hInt47 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (1443759932423989186503077067719761891892878725960201380391759876778502467153480693029631803638603004882110715245459911174870589654395752220552317265943229910260997983167177 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (1443759932423989186503077067719761891892878725960201380391759876778502467153480693029631803638603004882110715245459911174870589654395752220552317265943229910260997983167177 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G031082P05AtanShifted.hi) = q11EdgeS004G031082P05AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (1443759932426175216462417716214059705987806456713663194767876065527133092331914451505862974933974135323436754251083217713160715480214833178738718103812541980450183788240183 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (1443759932426175216462417716214059705987806456713663194767876065527133092331914451505862974933974135323436754251083217713160715480214833178738718103812541980450183788240183 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G031082P05AtanShifted.lo) = q11EdgeS004G031082P05AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G031082P05AtanValue_exact : atanI q11EdgeS004G031082P05AtanArgument = q11EdgeS004G031082P05AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G031082P05AtanArgument q11EdgeS004G031082P05AtanMagnitude q11EdgeS004G031082P05AtanPositive q11EdgeS004G031082P05AtanValue
    q11EdgeS004G031082P05AtanMagnitude_exact q11EdgeS004G031082P05AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G031082P05AtanArgument = N3.frac (3117631534980459253213) (3015058981325000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (3015058981325000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3015058981324999999999 rfl
  have hInt7 : (0 : Int) * 3015058981325000000000 ≤ (3117631534980459253213 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3117631534980459253213 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G031082P05AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G031082P05AtanPositive.lo = N3.frac (1443759932423989186503077067719761891892878725960201380391759876778502467153480693029631803638603004882110715245459911174870589654395752220552317265943229910260997983167177) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_09e1d11434ca390a
  have hBridge10 : q11EdgeS004G031082P05AtanPositive.hi = N3.frac (1443759932426175216462417716214059705987806456713663194767876065527133092331914451505862974933974135323436754251083217713160715480214833178738718103812541980450183788240183) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_4874a114e24e56df
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (881942623031 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) ≤ (1443759932423989186503077067719761891892878725960201380391759876778502467153480693029631803638603004882110715245459911174870589654395752220552317265943229910260997983167177 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1309646376475692196797949411318341901772294775409411926695798104940982415902945256075990205952394862855292108417160134290165696945107878002165589351424297478395831204708352 rfl
  have hInt13 : (1443759932423989186503077067719761891892878725960201380391759876778502467153480693029631803638603004882110715245459911174870589654395752220552317265943229910260997983167177 : Int) * 1099511627776 < ((881942623031 : Int)+1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 490278915671301340003126393046882754131008947295786479581971178211975919778799926110495405727541083908156264221096010712400115080153444386593975165951702521604168795291647 rfl
  have hBridge14 : (rdn q11EdgeS004G031082P05AtanPositive.lo) = N3.frac (881942623031) 1099511627776 := root129_rdn_cert (881942623031 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((881942623034 : Int)-1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) < (1443759932426175216462417716214059705987806456713663194767876065527133092331914451505862974933974135323436754251083217713160715480214833178738718103812541980450183788240183 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 113361151143444644844630832220518015786341801740883702052374719539297976930027448347617108172141376335745552539447762779228025710440611297144038167708346286329696782123007 rfl
  have hInt17 : (1443759932426175216462417716214059705987806456713663194767876065527133092331914451505862974933974135323436754251083217713160715480214833178738718103812541980450183788240183 : Int) * 1099511627776 ≤ (881942623034 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1686564141003548891956444972144706640116961920964314704225394563613660358751717733838868503507794570427702820098808382223337786314820711091615526349667653713670303217876992 rfl
  have hBridge18 : (rup q11EdgeS004G031082P05AtanPositive.hi) = N3.frac (881942623034) 1099511627776 := root129_rup_cert (881942623034 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G031082P05AtanValue.lo = N3.frac (881942623031) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G031082P05AtanValue.hi = N3.frac (440971311517) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (881942623031 : Int) * 1099511627776 = (881942623031 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G031082P05AtanPositive.lo) = q11EdgeS004G031082P05AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (881942623034 : Int) * 549755813888 = (440971311517 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G031082P05AtanPositive.hi) = q11EdgeS004G031082P05AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G031082P05 : EV := ⟨⟨((87856592255 : Rat) / 1099511627776), ((21964148065 : Rat) / 274877906944)⟩, ⟨((336577263951 : Rat) / 1099511627776), ((21036078997 : Rat) / 68719476736)⟩, ⟨((881942623031 : Rat) / 1099511627776), ((440971311517 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS004G031082P05AtU_exact : edge q11EdgeS004G031082P05U q11EdgeS004G031082Y = q11EdgeS004G031082P05 := by
  refine q11Edge082_exact q11EdgeS004G031082P05U q11EdgeS004G031082Y q11EdgeS004G031082P05LogArgument q11EdgeS004G031082P05AtanArgument q11EdgeS004G031082P05LogValue q11EdgeS004G031082P05AtanValue q11EdgeS004G031082P05
    q11EdgeS004G031082P05LogArgument_exact q11EdgeS004G031082P05AtanArgument_exact q11EdgeS004G031082P05LogValue_exact q11EdgeS004G031082P05AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G031082P05U = N3.frac (3117631534980459253213) (3193394913206731122500) := rfl
  have hBridge5 : q11EdgeS004G031082Y = N3.frac (1206023592530000000) (1277357965282692449) := rfl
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
  have hInt17 : 0 < (3193394913206731122500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3193394913206731122499 rfl
  have hInt18 : (0 : Int) * 3193394913206731122500 ≤ (3117631534980459253213 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3117631534980459253213 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G031082P05U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1277357965282692449 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1277357965282692448 rfl
  have hInt22 : (0 : Int) * 1277357965282692449 ≤ (1206023592530000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1206023592530000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G031082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G031082P05LogValue.lo = N3.frac (336577263951) (549755813888) := rfl
  have hBridge25 : q11EdgeS004G031082P05LogValue.hi = N3.frac (21036078997) (34359738368) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (336577263951 : Int) * (1099511627776 : Int) = (336577263951 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G031082P05LogValue.lo) = N3.frac (336577263951) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (21036078997 : Int) * (68719476736 : Int) = (21036078997 : Int) * 2 * 34359738368 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G031082P05LogValue.hi) = N3.frac (21036078997) (68719476736) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G031082P05AtanValue.lo = N3.frac (881942623031) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G031082P05AtanValue.hi = N3.frac (440971311517) (549755813888) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((336577263951 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-762934363825 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G031082P05LogValue.lo) - (1 : Rat)) = N3.frac (-762934363825) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (3193394913206731122500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (140446993566061247059997386342400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3117631534980459253213 : Int) * (-762934363825 : Int) * (140446993566061247059997386342400 : Int) = (-95141929271242996566255789688789 : Int) * 3193394913206731122500 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS004G031082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G031082P05LogValue.lo) - (1 : Rat))) = N3.frac (-95141929271242996566255789688789) (140446993566061247059997386342400) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1277357965282692449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (10972421372348534926562295808 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (1206023592530000000 : Int) * (881942623031 : Int) * (10972421372348534926562295808 : Int) = (8309715708071704199675234375 : Int) * 1277357965282692449 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G031082Y * q11EdgeS004G031082P05AtanValue.lo) = N3.frac (8309715708071704199675234375) (10972421372348534926562295808) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (140446993566061247059997386342400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (10972421372348534926562295808 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (140446993566061247059997386342400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-95141929271242996566255789688789 : Int) * 10972421372348534926562295808 + (8309715708071704199675234375 : Int) * 140446993566061247059997386342400) * (140446993566061247059997386342400 : Int) = (11222431792074817189587210311211 : Int) * 140446993566061247059997386342400 * 10972421372348534926562295808 := rfl
  have hBridge57 : ((q11EdgeS004G031082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G031082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS004G031082Y * q11EdgeS004G031082P05AtanValue.lo)) = N3.frac (11222431792074817189587210311211) (140446993566061247059997386342400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((21036078997 : Int) * 1 - (1 : Int) * 68719476736) * (68719476736 : Int) = (-47683397739 : Int) * 68719476736 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G031082P05LogValue.hi) - (1 : Rat)) = N3.frac (-47683397739) (68719476736) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (3193394913206731122500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (219448427446970698531245916160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (3117631534980459253213 : Int) * (-47683397739 : Int) * (219448427446970698531245916160000 : Int) = (-148659264486122330163838392685407 : Int) * 3193394913206731122500 * 68719476736 := rfl
  have hBridge67 : (q11EdgeS004G031082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G031082P05LogValue.hi) - (1 : Rat))) = N3.frac (-148659264486122330163838392685407) (219448427446970698531245916160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1277357965282692449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (5486210686174267463281147904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (1206023592530000000 : Int) * (440971311517 : Int) * (5486210686174267463281147904 : Int) = (4154857854049985188812578125 : Int) * 1277357965282692449 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS004G031082Y * q11EdgeS004G031082P05AtanValue.hi) = N3.frac (4154857854049985188812578125) (5486210686174267463281147904) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (219448427446970698531245916160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (5486210686174267463281147904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (219448427446970698531245916160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-148659264486122330163838392685407 : Int) * 5486210686174267463281147904 + (4154857854049985188812578125 : Int) * 219448427446970698531245916160000) * (219448427446970698531245916160000 : Int) = (17535049675877077388664732314593 : Int) * 219448427446970698531245916160000 * 5486210686174267463281147904 := rfl
  have hBridge77 : ((q11EdgeS004G031082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G031082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS004G031082Y * q11EdgeS004G031082P05AtanValue.hi)) = N3.frac (17535049675877077388664732314593) (219448427446970698531245916160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (140446993566061247059997386342400 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (87856592255 : Int) * 140446993566061247059997386342400 ≤ (11222431792074817189587210311211 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 135263635193651313540515533684736 rfl
  have hInt80 : (11222431792074817189587210311211 : Int) * 1099511627776 < ((87856592255 : Int)+1) * 140446993566061247059997386342400 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5183358372409933519481852657663 rfl
  have hBridge81 : (rdn ((q11EdgeS004G031082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G031082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS004G031082Y * q11EdgeS004G031082P05AtanValue.lo))) = N3.frac (87856592255) 1099511627776 := root129_rdn_cert (87856592255 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (219448427446970698531245916160000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((87856592260 : Int)-1) * 219448427446970698531245916160000 < (17535049675877077388664732314593 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 169377554516200611013438543495167 rfl
  have hInt84 : (17535049675877077388664732314593 : Int) * 1099511627776 ≤ (87856592260 : Int) * 219448427446970698531245916160000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 50070872930770087517807372664832 rfl
  have hBridge85 : (rup ((q11EdgeS004G031082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G031082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS004G031082Y * q11EdgeS004G031082P05AtanValue.hi))) = N3.frac (87856592260) 1099511627776 := root129_rup_cert (87856592260 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G031082P05.g.lo = N3.frac (87856592255) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (87856592255 : Int) * 1099511627776 = (87856592255 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G031082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G031082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS004G031082Y * q11EdgeS004G031082P05AtanValue.lo))) = q11EdgeS004G031082P05.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G031082P05.g.hi = N3.frac (21964148065) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (87856592260 : Int) * 274877906944 = (21964148065 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G031082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G031082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS004G031082Y * q11EdgeS004G031082P05AtanValue.hi))) = q11EdgeS004G031082P05.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G031082P05.l.lo = N3.frac (336577263951) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (336577263951 : Int) * 1099511627776 = (336577263951 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G031082P05LogValue.lo) = q11EdgeS004G031082P05.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G031082P05.l.hi = N3.frac (21036078997) (68719476736) := rfl
  have hInt102 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (21036078997 : Int) * 68719476736 = (21036078997 : Int) * 68719476736 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G031082P05LogValue.hi) = q11EdgeS004G031082P05.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G031082P05.a.lo = N3.frac (881942623031) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (881942623031 : Int) * 1099511627776 = (881942623031 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G031082P05AtanValue.lo = q11EdgeS004G031082P05.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G031082P05.a.hi = N3.frac (440971311517) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (440971311517 : Int) * 549755813888 = (440971311517 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS004G031082P05AtanValue.hi = q11EdgeS004G031082P05.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G031082P05_exact : edge (q11EdgeS004G031082X - pinnedEdge 5) q11EdgeS004G031082Y = q11EdgeS004G031082P05 := by
  rw [q11EdgeS004G031082P05U_exact]
  exact q11EdgeS004G031082P05AtU_exact

end Li2Lean.P0.Q11Data
end
