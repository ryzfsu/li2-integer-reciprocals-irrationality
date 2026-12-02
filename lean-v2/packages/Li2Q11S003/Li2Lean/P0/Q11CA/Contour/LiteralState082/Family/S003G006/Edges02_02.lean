/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S003G006.Coordinates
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
def q11EdgeS003G006082P02U : Rat := ((9501202928191262204429 : Rat) / 5047365536463761605000)
def q11EdgeS003G006082P02LogArgument : Rat := ((91514805131518276381412179967067040587216041 : Rat) / 25475898858682115980209165386272176025000000)
def q11EdgeS003G006082P02AtanArgument : Rat := ((9501202928191262204429 : Rat) / 1114427229050000000000)
theorem q11EdgeS003G006082P02U_exact : q11EdgeS003G006082X - pinnedEdge 2 = q11EdgeS003G006082P02U := by
  have hBridge1 : q11EdgeS003G006082X = N3.frac (12024885696423143006929) (5047365536463761605000) := rfl
  have hBridge2 : pinnedEdge 2 = N3.frac (16) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5047365536463761605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5047365536463761605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12024885696423143006929 : Int) * 32 - (16 : Int) * 5047365536463761605000) * (5047365536463761605000 : Int) = (9501202928191262204429 : Int) * 5047365536463761605000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G006082X - pinnedEdge 2) = N3.frac (9501202928191262204429) (5047365536463761605000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G006082P02U = N3.frac (9501202928191262204429) (5047365536463761605000) := rfl
  have hInt9 : (5047365536463761605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5047365536463761605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (9501202928191262204429 : Int) * 5047365536463761605000 = (9501202928191262204429 : Int) * 5047365536463761605000 := rfl
  have hBridge12 : (q11EdgeS003G006082X - pinnedEdge 2) = q11EdgeS003G006082P02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G006082P02LogArgument_exact : q11EdgeS003G006082P02U ^ 2 + q11EdgeS003G006082Y ^ 2 = q11EdgeS003G006082P02LogArgument := by
  have hBridge1 : q11EdgeS003G006082P02U = N3.frac (9501202928191262204429) (5047365536463761605000) := rfl
  have hInt2 : (5047365536463761605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5047365536463761605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25475898858682115980209165386272176025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (9501202928191262204429 : Int) * (9501202928191262204429 : Int) * (25475898858682115980209165386272176025000000 : Int) = (90272857082670215217509679967067040587216041 : Int) * 5047365536463761605000 * 5047365536463761605000 := rfl
  have hBridge6 : (q11EdgeS003G006082P02U * q11EdgeS003G006082P02U) = N3.frac (90272857082670215217509679967067040587216041) (25475898858682115980209165386272176025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G006082P02U ^ 2) = (q11EdgeS003G006082P02U * q11EdgeS003G006082P02U) := pow_two q11EdgeS003G006082P02U
  have hBridge8 : (q11EdgeS003G006082P02U ^ 2) = N3.frac (90272857082670215217509679967067040587216041) (25475898858682115980209165386272176025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G006082Y = N3.frac (222885445810000000) (1009473107292752321) := rfl
  have hInt10 : (1009473107292752321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1009473107292752321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1019035954347284639208366615450887041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (222885445810000000 : Int) * (222885445810000000 : Int) * (1019035954347284639208366615450887041 : Int) = (49677921953922446556100000000000000 : Int) * 1009473107292752321 * 1009473107292752321 := rfl
  have hBridge14 : (q11EdgeS003G006082Y * q11EdgeS003G006082Y) = N3.frac (49677921953922446556100000000000000) (1019035954347284639208366615450887041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G006082Y ^ 2) = (q11EdgeS003G006082Y * q11EdgeS003G006082Y) := pow_two q11EdgeS003G006082Y
  have hBridge16 : (q11EdgeS003G006082Y ^ 2) = N3.frac (49677921953922446556100000000000000) (1019035954347284639208366615450887041) := hBridge15.trans hBridge14
  have hInt17 : (25475898858682115980209165386272176025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1019035954347284639208366615450887041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25475898858682115980209165386272176025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((90272857082670215217509679967067040587216041 : Int) * 1019035954347284639208366615450887041 + (49677921953922446556100000000000000 : Int) * 25475898858682115980209165386272176025000000) * (25475898858682115980209165386272176025000000 : Int) = (91514805131518276381412179967067040587216041 : Int) * 25475898858682115980209165386272176025000000 * 1019035954347284639208366615450887041 := rfl
  have hBridge21 : ((q11EdgeS003G006082P02U ^ 2) + (q11EdgeS003G006082Y ^ 2)) = N3.frac (91514805131518276381412179967067040587216041) (25475898858682115980209165386272176025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G006082P02LogArgument = N3.frac (91514805131518276381412179967067040587216041) (25475898858682115980209165386272176025000000) := rfl
  have hInt23 : (25475898858682115980209165386272176025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25475898858682115980209165386272176025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (91514805131518276381412179967067040587216041 : Int) * 25475898858682115980209165386272176025000000 = (91514805131518276381412179967067040587216041 : Int) * 25475898858682115980209165386272176025000000 := rfl
  have hBridge26 : ((q11EdgeS003G006082P02U ^ 2) + (q11EdgeS003G006082Y ^ 2)) = q11EdgeS003G006082P02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G006082P02AtanArgument_exact : q11EdgeS003G006082P02U / q11EdgeS003G006082Y = q11EdgeS003G006082P02AtanArgument := by
  have hBridge1 : q11EdgeS003G006082P02U = N3.frac (9501202928191262204429) (5047365536463761605000) := rfl
  have hBridge2 : q11EdgeS003G006082Y = N3.frac (222885445810000000) (1009473107292752321) := rfl
  have hInt3 : (5047365536463761605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1009473107292752321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1114427229050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (222885445810000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (9501202928191262204429 : Int) * 1009473107292752321 * (1114427229050000000000 : Int) = (9501202928191262204429 : Int) * 5047365536463761605000 * (222885445810000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G006082P02U / q11EdgeS003G006082Y) = N3.frac (9501202928191262204429) (1114427229050000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G006082P02AtanArgument = N3.frac (9501202928191262204429) (1114427229050000000000) := rfl
  have hInt10 : (1114427229050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1114427229050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (9501202928191262204429 : Int) * 1114427229050000000000 = (9501202928191262204429 : Int) * 1114427229050000000000 := rfl
  have hBridge13 : (q11EdgeS003G006082P02U / q11EdgeS003G006082Y) = q11EdgeS003G006082P02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G006082P02LogK : Int := 2
def q11EdgeS003G006082P02LogDown : Rat := ((246854862987 : Rat) / 274877906944)
def q11EdgeS003G006082P02LogUp : Rat := ((987419451949 : Rat) / 1099511627776)
def q11EdgeS003G006082P02LogY : Rat := ((-28023043957 : Rat) / 521732769931)
theorem q11EdgeS003G006082P02LogK_exact : logRed q11EdgeS003G006082P02LogArgument = q11EdgeS003G006082P02LogK := by
  have hBridge1 : q11EdgeS003G006082P02LogArgument = N3.frac (91514805131518276381412179967067040587216041) (25475898858682115980209165386272176025000000) := rfl
  have hInt2 : (25475898858682115980209165386272176025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-8809154939805361883821649593997618208638439 : Int) * 91514805131518276381412179967067040587216041 + (31644343626953105261115262352832161083379206 : Int) * 25475898858682115980209165386272176025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G006082P02LogArgument.num = (91514805131518276381412179967067040587216041 : Int) ∧ q11EdgeS003G006082P02LogArgument.den = (25475898858682115980209165386272176025000000 : Nat) := N3.canonical hInt2 (-8809154939805361883821649593997618208638439) (31644343626953105261115262352832161083379206) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 146 ≤ 91514805131518276381412179967067040587216041 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (91514805131518276381412179967067040587216041 : Nat) < 2 ^ (146 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 91514805131518276381412179967067040587216041 = 146 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25475898858682115980209165386272176025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25475898858682115980209165386272176025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25475898858682115980209165386272176025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (25475898858682115980209165386272176025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (101903595434728463920836661545088704100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (91514805131518276381412179967067040587216041 : Int) * 1 * (101903595434728463920836661545088704100000000 : Int) = (91514805131518276381412179967067040587216041 : Int) * 25475898858682115980209165386272176025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS003G006082P02LogArgument / pow2z (2 : Int)) = N3.frac (91514805131518276381412179967067040587216041) (101903595434728463920836661545088704100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (101903595434728463920836661545088704100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 101903595434728463920836661545088704099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (91514805131518276381412179967067040587216041 : Int) * 3 ≤ (4 : Int) * 101903595434728463920836661545088704100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 133069966344359026539110106279153694638351877 rfl
  have hBridge42 : (q11EdgeS003G006082P02LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (101903595434728463920836661545088704100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 101903595434728463920836661545088704099999999 rfl
  have hInt45 : (2 : Int) * 101903595434728463920836661545088704100000000 ≤ (91514805131518276381412179967067040587216041 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 70737224525097901302563216811023713561648123 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G006082P02LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (146 : Int) - 144 = 2 := rfl
  have he : (Nat.log2 q11EdgeS003G006082P02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G006082P02LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 91514805131518276381412179967067040587216041 : Int) - (Nat.log2 25475898858682115980209165386272176025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G006082P02LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS003G006082P02LogDown_exact : rdn (q11EdgeS003G006082P02LogArgument / pow2z q11EdgeS003G006082P02LogK) = q11EdgeS003G006082P02LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G006082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G006082P02LogK]
  have hBridge8 : pow2z q11EdgeS003G006082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G006082P02LogArgument = N3.frac (91514805131518276381412179967067040587216041) (25475898858682115980209165386272176025000000) := rfl
  have hInt10 : (25475898858682115980209165386272176025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (101903595434728463920836661545088704100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (91514805131518276381412179967067040587216041 : Int) * 1 * (101903595434728463920836661545088704100000000 : Int) = (91514805131518276381412179967067040587216041 : Int) * 25475898858682115980209165386272176025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G006082P02LogArgument / pow2z q11EdgeS003G006082P02LogK) = N3.frac (91514805131518276381412179967067040587216041) (101903595434728463920836661545088704100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (101903595434728463920836661545088704100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (987419451948 : Int) * 101903595434728463920836661545088704100000000 ≤ (91514805131518276381412179967067040587216041 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 68803175511933424705084775101427549288354816 rfl
  have hInt18 : (91514805131518276381412179967067040587216041 : Int) * 1099511627776 < ((987419451948 : Int)+1) * 101903595434728463920836661545088704100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33100419922795039215751886443661154811645183 rfl
  have hBridge19 : (rdn (q11EdgeS003G006082P02LogArgument / pow2z q11EdgeS003G006082P02LogK)) = N3.frac (987419451948) 1099511627776 := root129_rdn_cert (987419451948 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G006082P02LogDown = N3.frac (246854862987) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (987419451948 : Int) * 274877906944 = (246854862987 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G006082P02LogArgument / pow2z q11EdgeS003G006082P02LogK)) = q11EdgeS003G006082P02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G006082P02LogUp_exact : rup (q11EdgeS003G006082P02LogArgument / pow2z q11EdgeS003G006082P02LogK) = q11EdgeS003G006082P02LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G006082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G006082P02LogK]
  have hBridge8 : pow2z q11EdgeS003G006082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G006082P02LogArgument = N3.frac (91514805131518276381412179967067040587216041) (25475898858682115980209165386272176025000000) := rfl
  have hInt10 : (25475898858682115980209165386272176025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (101903595434728463920836661545088704100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (91514805131518276381412179967067040587216041 : Int) * 1 * (101903595434728463920836661545088704100000000 : Int) = (91514805131518276381412179967067040587216041 : Int) * 25475898858682115980209165386272176025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G006082P02LogArgument / pow2z q11EdgeS003G006082P02LogK) = N3.frac (91514805131518276381412179967067040587216041) (101903595434728463920836661545088704100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (101903595434728463920836661545088704100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((987419451949 : Int)-1) * 101903595434728463920836661545088704100000000 < (91514805131518276381412179967067040587216041 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68803175511933424705084775101427549288354815 rfl
  have hInt18 : (91514805131518276381412179967067040587216041 : Int) * 1099511627776 ≤ (987419451949 : Int) * 101903595434728463920836661545088704100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 33100419922795039215751886443661154811645184 rfl
  have hBridge19 : (rup (q11EdgeS003G006082P02LogArgument / pow2z q11EdgeS003G006082P02LogK)) = N3.frac (987419451949) 1099511627776 := root129_rup_cert (987419451949 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G006082P02LogUp = N3.frac (987419451949) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (987419451949 : Int) * 1099511627776 = (987419451949 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G006082P02LogArgument / pow2z q11EdgeS003G006082P02LogK)) = q11EdgeS003G006082P02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G006082P02LogY_exact : logCoordinate q11EdgeS003G006082P02LogDown = q11EdgeS003G006082P02LogY := by
  have hBridge1 : q11EdgeS003G006082P02LogDown = N3.frac (246854862987) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((246854862987 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-28023043957 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS003G006082P02LogDown - (1 : Rat)) = N3.frac (-28023043957) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((246854862987 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (521732769931 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS003G006082P02LogDown + (1 : Rat)) = N3.frac (521732769931) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (521732769931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (521732769931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-28023043957 : Int) * 274877906944 * (521732769931 : Int) = (-28023043957 : Int) * 274877906944 * (521732769931 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G006082P02LogDown - (1 : Rat)) / (q11EdgeS003G006082P02LogDown + (1 : Rat))) = N3.frac (-28023043957) (521732769931) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G006082P02LogDown = ((q11EdgeS003G006082P02LogDown - (1 : Rat)) / (q11EdgeS003G006082P02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G006082P02LogDown = N3.frac (-28023043957) (521732769931) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G006082P02LogY = N3.frac (-28023043957) (521732769931) := rfl
  have hInt23 : (521732769931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (521732769931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-28023043957 : Int) * 521732769931 = (-28023043957 : Int) * 521732769931 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G006082P02LogDown = q11EdgeS003G006082P02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G006082P02LogH0 : Rat := ((5183254731368167848666488049638816334007870042907378425688402816368870905151054808447160020657223767161098640780554518668 : Rat) / 5178266458887050328576394103568539682273478800552215132666822154933270849190024561445269548389059220322069743363208210465)
def q11EdgeS003G006082P02LogH1 : Rat := ((6352132557258338255731218322868848355205255323653897014070272120882299575505126623267960878175747 : Rat) / 19023401024088529896616566424370694383549254851893456681185140249949654815309762821968022183641065)
def q11EdgeS003G006082P02LogH2 : Rat := ((14006123418686168668343492775791602835961484847175496052247329991081037408 : Rat) / 69886281325328407659027685757255454160594329237760367798858641900018375665)
def q11EdgeS003G006082P02LogH3 : Rat := ((7351963512105273675211002519865550745246351343295 : Rat) / 51348255880201717360365925407594440430149222354853)
def q11EdgeS003G006082P02LogH4 : Rat := ((3001323534352155143153012 : Rat) / 26948303238767503996731339)
def q11EdgeS003G006082P02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G006082P02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G006082P02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G006082P02LogP1 : Rat := ((785290992615954217849 : Rat) / 272205083219873777744761)
def q11EdgeS003G006082P02LogP2 : Rat := ((616681943083750661901850230901973350186801 : Rat) / 74095607330738408889416919780078557619262947121)
def q11EdgeS003G006082P02LogP3 : Rat := ((484274775212573940279313748513529908706921387301545187998411049 : Rat) / 20169200959690738141133531243075167145914669332686974833725437777783081)
def q11EdgeS003G006082P02LogP4 : Rat := ((380296618925550290825352324744253163990251334811686761904151974075661547541594613601 : Rat) / 5490159025710975439138980209053591452683767634024085622275653751789222168920566470986442188641)
def q11EdgeS003G006082P02LogP5 : Rat := ((298643509364536668489035965995165085296743455626852423243840057773693958822597428639813821206835332364249 : Rat) / 1494449194483997208824356162646043198347324329163698450986095860009601976678217766650871442536525027509976837911459801)
def q11EdgeS003G006082P02LogP6 : Rat := ((234522057907189019244443885517465810103026353668307906564206339219351250621455321407278018455261469515406988943966948765280401 : Rat) / 406796667352389792438613710569392852743167034022139993979206899839517580137888513138791924772862412165544413160358890329835800809315089852561)
theorem q11EdgeS003G006082P02LogH6_exact : hsum (q11EdgeS003G006082P02LogY ^ 2) 6 0 = q11EdgeS003G006082P02LogH6 := by
  have hBridge1 : q11EdgeS003G006082P02LogY = N3.frac (-28023043957) (521732769931) := rfl
  have hInt2 : (521732769931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (521732769931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (272205083219873777744761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-28023043957 : Int) * (-28023043957 : Int) * (272205083219873777744761 : Int) = (785290992615954217849 : Int) * 521732769931 * 521732769931 := rfl
  have hBridge6 : (q11EdgeS003G006082P02LogY * q11EdgeS003G006082P02LogY) = N3.frac (785290992615954217849) (272205083219873777744761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G006082P02LogY ^ 2) = (q11EdgeS003G006082P02LogY * q11EdgeS003G006082P02LogY) := pow_two q11EdgeS003G006082P02LogY
  have hBridge8 : (q11EdgeS003G006082P02LogY ^ 2) = N3.frac (785290992615954217849) (272205083219873777744761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G006082P02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G006082P02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G006082P02LogH5_exact : hsum (q11EdgeS003G006082P02LogY ^ 2) 5 1 = q11EdgeS003G006082P02LogH5 := by
  have hBridge1 : q11EdgeS003G006082P02LogY = N3.frac (-28023043957) (521732769931) := rfl
  have hInt2 : (521732769931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (521732769931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (272205083219873777744761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-28023043957 : Int) * (-28023043957 : Int) * (272205083219873777744761 : Int) = (785290992615954217849 : Int) * 521732769931 * 521732769931 := rfl
  have hBridge6 : (q11EdgeS003G006082P02LogY * q11EdgeS003G006082P02LogY) = N3.frac (785290992615954217849) (272205083219873777744761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G006082P02LogY ^ 2) = (q11EdgeS003G006082P02LogY * q11EdgeS003G006082P02LogY) := pow_two q11EdgeS003G006082P02LogY
  have hBridge8 : (q11EdgeS003G006082P02LogY ^ 2) = N3.frac (785290992615954217849) (272205083219873777744761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G006082P02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G006082P02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (272205083219873777744761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (785290992615954217849 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 272205083219873777744761 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G006082P02LogY ^ 2) * q11EdgeS003G006082P02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G006082P02LogY ^ 2) * q11EdgeS003G006082P02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G006082P02LogY ^ 2) * q11EdgeS003G006082P02LogH6)) = q11EdgeS003G006082P02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G006082P02LogY ^ 2) 5 0 q11EdgeS003G006082P02LogH6 q11EdgeS003G006082P02LogH5 q11EdgeS003G006082P02LogH6_exact hBridge32
theorem q11EdgeS003G006082P02LogH4_exact : hsum (q11EdgeS003G006082P02LogY ^ 2) 4 2 = q11EdgeS003G006082P02LogH4 := by
  have hBridge1 : q11EdgeS003G006082P02LogY = N3.frac (-28023043957) (521732769931) := rfl
  have hInt2 : (521732769931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (521732769931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (272205083219873777744761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-28023043957 : Int) * (-28023043957 : Int) * (272205083219873777744761 : Int) = (785290992615954217849 : Int) * 521732769931 * 521732769931 := rfl
  have hBridge6 : (q11EdgeS003G006082P02LogY * q11EdgeS003G006082P02LogY) = N3.frac (785290992615954217849) (272205083219873777744761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G006082P02LogY ^ 2) = (q11EdgeS003G006082P02LogY * q11EdgeS003G006082P02LogY) := pow_two q11EdgeS003G006082P02LogY
  have hBridge8 : (q11EdgeS003G006082P02LogY ^ 2) = N3.frac (785290992615954217849) (272205083219873777744761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G006082P02LogH4 = N3.frac (3001323534352155143153012) (26948303238767503996731339) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G006082P02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (272205083219873777744761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2994255915418611555192371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (785290992615954217849 : Int) * (1 : Int) * (2994255915418611555192371 : Int) = (785290992615954217849 : Int) * 272205083219873777744761 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G006082P02LogY ^ 2) * q11EdgeS003G006082P02LogH5) = N3.frac (785290992615954217849) (2994255915418611555192371) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2994255915418611555192371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (26948303238767503996731339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2994255915418611555192371 + (785290992615954217849 : Int) * 9) * (26948303238767503996731339 : Int) = (3001323534352155143153012 : Int) * 9 * 2994255915418611555192371 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G006082P02LogY ^ 2) * q11EdgeS003G006082P02LogH5)) = N3.frac (3001323534352155143153012) (26948303238767503996731339) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (26948303238767503996731339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (26948303238767503996731339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3001323534352155143153012 : Int) * 26948303238767503996731339 = (3001323534352155143153012 : Int) * 26948303238767503996731339 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G006082P02LogY ^ 2) * q11EdgeS003G006082P02LogH5)) = q11EdgeS003G006082P02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G006082P02LogY ^ 2) 4 1 q11EdgeS003G006082P02LogH5 q11EdgeS003G006082P02LogH4 q11EdgeS003G006082P02LogH5_exact hBridge32
theorem q11EdgeS003G006082P02LogH3_exact : hsum (q11EdgeS003G006082P02LogY ^ 2) 3 3 = q11EdgeS003G006082P02LogH3 := by
  have hBridge1 : q11EdgeS003G006082P02LogY = N3.frac (-28023043957) (521732769931) := rfl
  have hInt2 : (521732769931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (521732769931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (272205083219873777744761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-28023043957 : Int) * (-28023043957 : Int) * (272205083219873777744761 : Int) = (785290992615954217849 : Int) * 521732769931 * 521732769931 := rfl
  have hBridge6 : (q11EdgeS003G006082P02LogY * q11EdgeS003G006082P02LogY) = N3.frac (785290992615954217849) (272205083219873777744761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G006082P02LogY ^ 2) = (q11EdgeS003G006082P02LogY * q11EdgeS003G006082P02LogY) := pow_two q11EdgeS003G006082P02LogY
  have hBridge8 : (q11EdgeS003G006082P02LogY ^ 2) = N3.frac (785290992615954217849) (272205083219873777744761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G006082P02LogH3 = N3.frac (7351963512105273675211002519865550745246351343295) (51348255880201717360365925407594440430149222354853) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G006082P02LogH4 = N3.frac (3001323534352155143153012) (26948303238767503996731339) := rfl
  have hInt19 : (272205083219873777744761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (26948303238767503996731339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7335465125743102480052275058227777204307031764979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (785290992615954217849 : Int) * (3001323534352155143153012 : Int) * (7335465125743102480052275058227777204307031764979 : Int) = (2356912337453027879818208805396220134188511188 : Int) * 272205083219873777744761 * 26948303238767503996731339 := rfl
  have hBridge23 : ((q11EdgeS003G006082P02LogY ^ 2) * q11EdgeS003G006082P02LogH4) = N3.frac (2356912337453027879818208805396220134188511188) (7335465125743102480052275058227777204307031764979) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7335465125743102480052275058227777204307031764979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (51348255880201717360365925407594440430149222354853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 7335465125743102480052275058227777204307031764979 + (2356912337453027879818208805396220134188511188 : Int) * 7) * (51348255880201717360365925407594440430149222354853 : Int) = (7351963512105273675211002519865550745246351343295 : Int) * 7 * 7335465125743102480052275058227777204307031764979 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G006082P02LogY ^ 2) * q11EdgeS003G006082P02LogH4)) = N3.frac (7351963512105273675211002519865550745246351343295) (51348255880201717360365925407594440430149222354853) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (51348255880201717360365925407594440430149222354853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (51348255880201717360365925407594440430149222354853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (7351963512105273675211002519865550745246351343295 : Int) * 51348255880201717360365925407594440430149222354853 = (7351963512105273675211002519865550745246351343295 : Int) * 51348255880201717360365925407594440430149222354853 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G006082P02LogY ^ 2) * q11EdgeS003G006082P02LogH4)) = q11EdgeS003G006082P02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G006082P02LogY ^ 2) 3 2 q11EdgeS003G006082P02LogH4 q11EdgeS003G006082P02LogH3 q11EdgeS003G006082P02LogH4_exact hBridge32
theorem q11EdgeS003G006082P02LogH2_exact : hsum (q11EdgeS003G006082P02LogY ^ 2) 2 4 = q11EdgeS003G006082P02LogH2 := by
  have hBridge1 : q11EdgeS003G006082P02LogY = N3.frac (-28023043957) (521732769931) := rfl
  have hInt2 : (521732769931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (521732769931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (272205083219873777744761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-28023043957 : Int) * (-28023043957 : Int) * (272205083219873777744761 : Int) = (785290992615954217849 : Int) * 521732769931 * 521732769931 := rfl
  have hBridge6 : (q11EdgeS003G006082P02LogY * q11EdgeS003G006082P02LogY) = N3.frac (785290992615954217849) (272205083219873777744761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G006082P02LogY ^ 2) = (q11EdgeS003G006082P02LogY * q11EdgeS003G006082P02LogY) := pow_two q11EdgeS003G006082P02LogY
  have hBridge8 : (q11EdgeS003G006082P02LogY ^ 2) = N3.frac (785290992615954217849) (272205083219873777744761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G006082P02LogH2 = N3.frac (14006123418686168668343492775791602835961484847175496052247329991081037408) (69886281325328407659027685757255454160594329237760367798858641900018375665) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G006082P02LogH3 = N3.frac (7351963512105273675211002519865550745246351343295) (51348255880201717360365925407594440430149222354853) := rfl
  have hInt19 : (272205083219873777744761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (51348255880201717360365925407594440430149222354853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13977256265065681531805537151451090832118865847552073559771728380003675133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (785290992615954217849 : Int) * (7351963512105273675211002519865550745246351343295 : Int) * (13977256265065681531805537151451090832118865847552073559771728380003675133 : Int) = (5773430724097427307591124868102400768523799924684498495120322215472455 : Int) * 272205083219873777744761 * 51348255880201717360365925407594440430149222354853 := rfl
  have hBridge23 : ((q11EdgeS003G006082P02LogY ^ 2) * q11EdgeS003G006082P02LogH3) = N3.frac (5773430724097427307591124868102400768523799924684498495120322215472455) (13977256265065681531805537151451090832118865847552073559771728380003675133) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (13977256265065681531805537151451090832118865847552073559771728380003675133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (69886281325328407659027685757255454160594329237760367798858641900018375665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 13977256265065681531805537151451090832118865847552073559771728380003675133 + (5773430724097427307591124868102400768523799924684498495120322215472455 : Int) * 5) * (69886281325328407659027685757255454160594329237760367798858641900018375665 : Int) = (14006123418686168668343492775791602835961484847175496052247329991081037408 : Int) * 5 * 13977256265065681531805537151451090832118865847552073559771728380003675133 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G006082P02LogY ^ 2) * q11EdgeS003G006082P02LogH3)) = N3.frac (14006123418686168668343492775791602835961484847175496052247329991081037408) (69886281325328407659027685757255454160594329237760367798858641900018375665) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (69886281325328407659027685757255454160594329237760367798858641900018375665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (69886281325328407659027685757255454160594329237760367798858641900018375665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (14006123418686168668343492775791602835961484847175496052247329991081037408 : Int) * 69886281325328407659027685757255454160594329237760367798858641900018375665 = (14006123418686168668343492775791602835961484847175496052247329991081037408 : Int) * 69886281325328407659027685757255454160594329237760367798858641900018375665 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G006082P02LogY ^ 2) * q11EdgeS003G006082P02LogH3)) = q11EdgeS003G006082P02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G006082P02LogY ^ 2) 2 3 q11EdgeS003G006082P02LogH3 q11EdgeS003G006082P02LogH2 q11EdgeS003G006082P02LogH3_exact hBridge32
theorem q11EdgeS003G006082P02LogH1_exact : hsum (q11EdgeS003G006082P02LogY ^ 2) 1 5 = q11EdgeS003G006082P02LogH1 := by
  have hBridge1 : q11EdgeS003G006082P02LogY = N3.frac (-28023043957) (521732769931) := rfl
  have hInt2 : (521732769931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (521732769931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (272205083219873777744761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-28023043957 : Int) * (-28023043957 : Int) * (272205083219873777744761 : Int) = (785290992615954217849 : Int) * 521732769931 * 521732769931 := rfl
  have hBridge6 : (q11EdgeS003G006082P02LogY * q11EdgeS003G006082P02LogY) = N3.frac (785290992615954217849) (272205083219873777744761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G006082P02LogY ^ 2) = (q11EdgeS003G006082P02LogY * q11EdgeS003G006082P02LogY) := pow_two q11EdgeS003G006082P02LogY
  have hBridge8 : (q11EdgeS003G006082P02LogY ^ 2) = N3.frac (785290992615954217849) (272205083219873777744761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G006082P02LogH1 = N3.frac (6352132557258338255731218322868848355205255323653897014070272120882299575505126623267960878175747) (19023401024088529896616566424370694383549254851893456681185140249949654815309762821968022183641065) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G006082P02LogH2 = N3.frac (14006123418686168668343492775791602835961484847175496052247329991081037408) (69886281325328407659027685757255454160594329237760367798858641900018375665) := rfl
  have hInt19 : (272205083219873777744761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (69886281325328407659027685757255454160594329237760367798858641900018375665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (19023401024088529896616566424370694383549254851893456681185140249949654815309762821968022183641065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (785290992615954217849 : Int) * (14006123418686168668343492775791602835961484847175496052247329991081037408 : Int) * (19023401024088529896616566424370694383549254851893456681185140249949654815309762821968022183641065 : Int) = (10998882562161623525696181411950227355503706356078120341892037565747970401872349278620150295392 : Int) * 272205083219873777744761 * 69886281325328407659027685757255454160594329237760367798858641900018375665 := rfl
  have hBridge23 : ((q11EdgeS003G006082P02LogY ^ 2) * q11EdgeS003G006082P02LogH2) = N3.frac (10998882562161623525696181411950227355503706356078120341892037565747970401872349278620150295392) (19023401024088529896616566424370694383549254851893456681185140249949654815309762821968022183641065) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (19023401024088529896616566424370694383549254851893456681185140249949654815309762821968022183641065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (19023401024088529896616566424370694383549254851893456681185140249949654815309762821968022183641065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 19023401024088529896616566424370694383549254851893456681185140249949654815309762821968022183641065 + (10998882562161623525696181411950227355503706356078120341892037565747970401872349278620150295392 : Int) * 3) * (19023401024088529896616566424370694383549254851893456681185140249949654815309762821968022183641065 : Int) = (6352132557258338255731218322868848355205255323653897014070272120882299575505126623267960878175747 : Int) * 3 * 19023401024088529896616566424370694383549254851893456681185140249949654815309762821968022183641065 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G006082P02LogY ^ 2) * q11EdgeS003G006082P02LogH2)) = N3.frac (6352132557258338255731218322868848355205255323653897014070272120882299575505126623267960878175747) (19023401024088529896616566424370694383549254851893456681185140249949654815309762821968022183641065) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (19023401024088529896616566424370694383549254851893456681185140249949654815309762821968022183641065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (19023401024088529896616566424370694383549254851893456681185140249949654815309762821968022183641065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6352132557258338255731218322868848355205255323653897014070272120882299575505126623267960878175747 : Int) * 19023401024088529896616566424370694383549254851893456681185140249949654815309762821968022183641065 = (6352132557258338255731218322868848355205255323653897014070272120882299575505126623267960878175747 : Int) * 19023401024088529896616566424370694383549254851893456681185140249949654815309762821968022183641065 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G006082P02LogY ^ 2) * q11EdgeS003G006082P02LogH2)) = q11EdgeS003G006082P02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G006082P02LogY ^ 2) 1 4 q11EdgeS003G006082P02LogH2 q11EdgeS003G006082P02LogH1 q11EdgeS003G006082P02LogH2_exact hBridge32
theorem q11EdgeS003G006082P02LogH0_exact : hsum (q11EdgeS003G006082P02LogY ^ 2) 0 6 = q11EdgeS003G006082P02LogH0 := by
  have hBridge1 : q11EdgeS003G006082P02LogY = N3.frac (-28023043957) (521732769931) := rfl
  have hInt2 : (521732769931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (521732769931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (272205083219873777744761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-28023043957 : Int) * (-28023043957 : Int) * (272205083219873777744761 : Int) = (785290992615954217849 : Int) * 521732769931 * 521732769931 := rfl
  have hBridge6 : (q11EdgeS003G006082P02LogY * q11EdgeS003G006082P02LogY) = N3.frac (785290992615954217849) (272205083219873777744761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G006082P02LogY ^ 2) = (q11EdgeS003G006082P02LogY * q11EdgeS003G006082P02LogY) := pow_two q11EdgeS003G006082P02LogY
  have hBridge8 : (q11EdgeS003G006082P02LogY ^ 2) = N3.frac (785290992615954217849) (272205083219873777744761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G006082P02LogH0 = N3.frac (5183254731368167848666488049638816334007870042907378425688402816368870905151054808447160020657223767161098640780554518668) (5178266458887050328576394103568539682273478800552215132666822154933270849190024561445269548389059220322069743363208210465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G006082P02LogH1 = N3.frac (6352132557258338255731218322868848355205255323653897014070272120882299575505126623267960878175747) (19023401024088529896616566424370694383549254851893456681185140249949654815309762821968022183641065) := rfl
  have hInt19 : (272205083219873777744761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (19023401024088529896616566424370694383549254851893456681185140249949654815309762821968022183641065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5178266458887050328576394103568539682273478800552215132666822154933270849190024561445269548389059220322069743363208210465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (785290992615954217849 : Int) * (6352132557258338255731218322868848355205255323653897014070272120882299575505126623267960878175747 : Int) * (5178266458887050328576394103568539682273478800552215132666822154933270849190024561445269548389059220322069743363208210465 : Int) = (4988272481117520090093946070276651734391242355163293021580661435600055961030247001890472268164546839028897417346308203 : Int) * 272205083219873777744761 * 19023401024088529896616566424370694383549254851893456681185140249949654815309762821968022183641065 := rfl
  have hBridge23 : ((q11EdgeS003G006082P02LogY ^ 2) * q11EdgeS003G006082P02LogH1) = N3.frac (4988272481117520090093946070276651734391242355163293021580661435600055961030247001890472268164546839028897417346308203) (5178266458887050328576394103568539682273478800552215132666822154933270849190024561445269548389059220322069743363208210465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5178266458887050328576394103568539682273478800552215132666822154933270849190024561445269548389059220322069743363208210465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5178266458887050328576394103568539682273478800552215132666822154933270849190024561445269548389059220322069743363208210465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 5178266458887050328576394103568539682273478800552215132666822154933270849190024561445269548389059220322069743363208210465 + (4988272481117520090093946070276651734391242355163293021580661435600055961030247001890472268164546839028897417346308203 : Int) * 1) * (5178266458887050328576394103568539682273478800552215132666822154933270849190024561445269548389059220322069743363208210465 : Int) = (5183254731368167848666488049638816334007870042907378425688402816368870905151054808447160020657223767161098640780554518668 : Int) * 1 * 5178266458887050328576394103568539682273478800552215132666822154933270849190024561445269548389059220322069743363208210465 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G006082P02LogY ^ 2) * q11EdgeS003G006082P02LogH1)) = N3.frac (5183254731368167848666488049638816334007870042907378425688402816368870905151054808447160020657223767161098640780554518668) (5178266458887050328576394103568539682273478800552215132666822154933270849190024561445269548389059220322069743363208210465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5178266458887050328576394103568539682273478800552215132666822154933270849190024561445269548389059220322069743363208210465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5178266458887050328576394103568539682273478800552215132666822154933270849190024561445269548389059220322069743363208210465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5183254731368167848666488049638816334007870042907378425688402816368870905151054808447160020657223767161098640780554518668 : Int) * 5178266458887050328576394103568539682273478800552215132666822154933270849190024561445269548389059220322069743363208210465 = (5183254731368167848666488049638816334007870042907378425688402816368870905151054808447160020657223767161098640780554518668 : Int) * 5178266458887050328576394103568539682273478800552215132666822154933270849190024561445269548389059220322069743363208210465 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G006082P02LogY ^ 2) * q11EdgeS003G006082P02LogH1)) = q11EdgeS003G006082P02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G006082P02LogY ^ 2) 0 5 q11EdgeS003G006082P02LogH1 q11EdgeS003G006082P02LogH0 q11EdgeS003G006082P02LogH1_exact hBridge32
theorem q11EdgeS003G006082P02LogP0_exact : (q11EdgeS003G006082P02LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G006082P02LogP0 := by
  have hBridge1 : q11EdgeS003G006082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G006082P02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G006082P02LogP1_exact : (q11EdgeS003G006082P02LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G006082P02LogP1 := by
  have hBridge1 : q11EdgeS003G006082P02LogP1 = N3.frac (785290992615954217849) (272205083219873777744761) := rfl
  have hBridge2 : q11EdgeS003G006082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G006082P02LogY = N3.frac (-28023043957) (521732769931) := rfl
  have hInt4 : (521732769931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (521732769931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (272205083219873777744761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-28023043957 : Int) * (-28023043957 : Int) * (272205083219873777744761 : Int) = (785290992615954217849 : Int) * 521732769931 * 521732769931 := rfl
  have hBridge8 : (q11EdgeS003G006082P02LogY * q11EdgeS003G006082P02LogY) = N3.frac (785290992615954217849) (272205083219873777744761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G006082P02LogY ^ 2) = (q11EdgeS003G006082P02LogY * q11EdgeS003G006082P02LogY) := pow_two q11EdgeS003G006082P02LogY
  have hBridge10 : (q11EdgeS003G006082P02LogY ^ 2) = N3.frac (785290992615954217849) (272205083219873777744761) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (272205083219873777744761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (272205083219873777744761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (785290992615954217849 : Int) * (272205083219873777744761 : Int) = (785290992615954217849 : Int) * 1 * 272205083219873777744761 := rfl
  have hBridge15 : (q11EdgeS003G006082P02LogP0 * (q11EdgeS003G006082P02LogY ^ 2)) = N3.frac (785290992615954217849) (272205083219873777744761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (272205083219873777744761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (272205083219873777744761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (785290992615954217849 : Int) * 272205083219873777744761 = (785290992615954217849 : Int) * 272205083219873777744761 := rfl
  have hBridge19 : (q11EdgeS003G006082P02LogP0 * (q11EdgeS003G006082P02LogY ^ 2)) = q11EdgeS003G006082P02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G006082P02LogY ^ 2) 0 q11EdgeS003G006082P02LogP0 q11EdgeS003G006082P02LogP1 q11EdgeS003G006082P02LogP0_exact hBridge19
theorem q11EdgeS003G006082P02LogP2_exact : (q11EdgeS003G006082P02LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G006082P02LogP2 := by
  have hBridge1 : q11EdgeS003G006082P02LogP2 = N3.frac (616681943083750661901850230901973350186801) (74095607330738408889416919780078557619262947121) := rfl
  have hBridge2 : q11EdgeS003G006082P02LogP1 = N3.frac (785290992615954217849) (272205083219873777744761) := rfl
  have hBridge3 : q11EdgeS003G006082P02LogY = N3.frac (-28023043957) (521732769931) := rfl
  have hInt4 : (521732769931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (521732769931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (272205083219873777744761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-28023043957 : Int) * (-28023043957 : Int) * (272205083219873777744761 : Int) = (785290992615954217849 : Int) * 521732769931 * 521732769931 := rfl
  have hBridge8 : (q11EdgeS003G006082P02LogY * q11EdgeS003G006082P02LogY) = N3.frac (785290992615954217849) (272205083219873777744761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G006082P02LogY ^ 2) = (q11EdgeS003G006082P02LogY * q11EdgeS003G006082P02LogY) := pow_two q11EdgeS003G006082P02LogY
  have hBridge10 : (q11EdgeS003G006082P02LogY ^ 2) = N3.frac (785290992615954217849) (272205083219873777744761) := hBridge9.trans hBridge8
  have hInt11 : (272205083219873777744761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (272205083219873777744761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (74095607330738408889416919780078557619262947121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (785290992615954217849 : Int) * (785290992615954217849 : Int) * (74095607330738408889416919780078557619262947121 : Int) = (616681943083750661901850230901973350186801 : Int) * 272205083219873777744761 * 272205083219873777744761 := rfl
  have hBridge15 : (q11EdgeS003G006082P02LogP1 * (q11EdgeS003G006082P02LogY ^ 2)) = N3.frac (616681943083750661901850230901973350186801) (74095607330738408889416919780078557619262947121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (74095607330738408889416919780078557619262947121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (74095607330738408889416919780078557619262947121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (616681943083750661901850230901973350186801 : Int) * 74095607330738408889416919780078557619262947121 = (616681943083750661901850230901973350186801 : Int) * 74095607330738408889416919780078557619262947121 := rfl
  have hBridge19 : (q11EdgeS003G006082P02LogP1 * (q11EdgeS003G006082P02LogY ^ 2)) = q11EdgeS003G006082P02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G006082P02LogY ^ 2) 1 q11EdgeS003G006082P02LogP1 q11EdgeS003G006082P02LogP2 q11EdgeS003G006082P02LogP1_exact hBridge19
theorem q11EdgeS003G006082P02LogP3_exact : (q11EdgeS003G006082P02LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G006082P02LogP3 := by
  have hBridge1 : q11EdgeS003G006082P02LogP3 = N3.frac (484274775212573940279313748513529908706921387301545187998411049) (20169200959690738141133531243075167145914669332686974833725437777783081) := rfl
  have hBridge2 : q11EdgeS003G006082P02LogP2 = N3.frac (616681943083750661901850230901973350186801) (74095607330738408889416919780078557619262947121) := rfl
  have hBridge3 : q11EdgeS003G006082P02LogY = N3.frac (-28023043957) (521732769931) := rfl
  have hInt4 : (521732769931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (521732769931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (272205083219873777744761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-28023043957 : Int) * (-28023043957 : Int) * (272205083219873777744761 : Int) = (785290992615954217849 : Int) * 521732769931 * 521732769931 := rfl
  have hBridge8 : (q11EdgeS003G006082P02LogY * q11EdgeS003G006082P02LogY) = N3.frac (785290992615954217849) (272205083219873777744761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G006082P02LogY ^ 2) = (q11EdgeS003G006082P02LogY * q11EdgeS003G006082P02LogY) := pow_two q11EdgeS003G006082P02LogY
  have hBridge10 : (q11EdgeS003G006082P02LogY ^ 2) = N3.frac (785290992615954217849) (272205083219873777744761) := hBridge9.trans hBridge8
  have hInt11 : (74095607330738408889416919780078557619262947121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (272205083219873777744761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (20169200959690738141133531243075167145914669332686974833725437777783081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (616681943083750661901850230901973350186801 : Int) * (785290992615954217849 : Int) * (20169200959690738141133531243075167145914669332686974833725437777783081 : Int) = (484274775212573940279313748513529908706921387301545187998411049 : Int) * 74095607330738408889416919780078557619262947121 * 272205083219873777744761 := rfl
  have hBridge15 : (q11EdgeS003G006082P02LogP2 * (q11EdgeS003G006082P02LogY ^ 2)) = N3.frac (484274775212573940279313748513529908706921387301545187998411049) (20169200959690738141133531243075167145914669332686974833725437777783081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (20169200959690738141133531243075167145914669332686974833725437777783081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (20169200959690738141133531243075167145914669332686974833725437777783081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (484274775212573940279313748513529908706921387301545187998411049 : Int) * 20169200959690738141133531243075167145914669332686974833725437777783081 = (484274775212573940279313748513529908706921387301545187998411049 : Int) * 20169200959690738141133531243075167145914669332686974833725437777783081 := rfl
  have hBridge19 : (q11EdgeS003G006082P02LogP2 * (q11EdgeS003G006082P02LogY ^ 2)) = q11EdgeS003G006082P02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G006082P02LogY ^ 2) 2 q11EdgeS003G006082P02LogP2 q11EdgeS003G006082P02LogP3 q11EdgeS003G006082P02LogP2_exact hBridge19
theorem q11EdgeS003G006082P02LogP4_exact : (q11EdgeS003G006082P02LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G006082P02LogP4 := by
  have hBridge1 : q11EdgeS003G006082P02LogP4 = N3.frac (380296618925550290825352324744253163990251334811686761904151974075661547541594613601) (5490159025710975439138980209053591452683767634024085622275653751789222168920566470986442188641) := rfl
  have hBridge2 : q11EdgeS003G006082P02LogP3 = N3.frac (484274775212573940279313748513529908706921387301545187998411049) (20169200959690738141133531243075167145914669332686974833725437777783081) := rfl
  have hBridge3 : q11EdgeS003G006082P02LogY = N3.frac (-28023043957) (521732769931) := rfl
  have hInt4 : (521732769931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (521732769931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (272205083219873777744761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-28023043957 : Int) * (-28023043957 : Int) * (272205083219873777744761 : Int) = (785290992615954217849 : Int) * 521732769931 * 521732769931 := rfl
  have hBridge8 : (q11EdgeS003G006082P02LogY * q11EdgeS003G006082P02LogY) = N3.frac (785290992615954217849) (272205083219873777744761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G006082P02LogY ^ 2) = (q11EdgeS003G006082P02LogY * q11EdgeS003G006082P02LogY) := pow_two q11EdgeS003G006082P02LogY
  have hBridge10 : (q11EdgeS003G006082P02LogY ^ 2) = N3.frac (785290992615954217849) (272205083219873777744761) := hBridge9.trans hBridge8
  have hInt11 : (20169200959690738141133531243075167145914669332686974833725437777783081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (272205083219873777744761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5490159025710975439138980209053591452683767634024085622275653751789222168920566470986442188641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (484274775212573940279313748513529908706921387301545187998411049 : Int) * (785290992615954217849 : Int) * (5490159025710975439138980209053591452683767634024085622275653751789222168920566470986442188641 : Int) = (380296618925550290825352324744253163990251334811686761904151974075661547541594613601 : Int) * 20169200959690738141133531243075167145914669332686974833725437777783081 * 272205083219873777744761 := rfl
  have hBridge15 : (q11EdgeS003G006082P02LogP3 * (q11EdgeS003G006082P02LogY ^ 2)) = N3.frac (380296618925550290825352324744253163990251334811686761904151974075661547541594613601) (5490159025710975439138980209053591452683767634024085622275653751789222168920566470986442188641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5490159025710975439138980209053591452683767634024085622275653751789222168920566470986442188641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5490159025710975439138980209053591452683767634024085622275653751789222168920566470986442188641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (380296618925550290825352324744253163990251334811686761904151974075661547541594613601 : Int) * 5490159025710975439138980209053591452683767634024085622275653751789222168920566470986442188641 = (380296618925550290825352324744253163990251334811686761904151974075661547541594613601 : Int) * 5490159025710975439138980209053591452683767634024085622275653751789222168920566470986442188641 := rfl
  have hBridge19 : (q11EdgeS003G006082P02LogP3 * (q11EdgeS003G006082P02LogY ^ 2)) = q11EdgeS003G006082P02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G006082P02LogY ^ 2) 3 q11EdgeS003G006082P02LogP3 q11EdgeS003G006082P02LogP4 q11EdgeS003G006082P02LogP3_exact hBridge19
theorem q11EdgeS003G006082P02LogP5_exact : (q11EdgeS003G006082P02LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G006082P02LogP5 := by
  have hBridge1 : q11EdgeS003G006082P02LogP5 = N3.frac (298643509364536668489035965995165085296743455626852423243840057773693958822597428639813821206835332364249) (1494449194483997208824356162646043198347324329163698450986095860009601976678217766650871442536525027509976837911459801) := rfl
  have hBridge2 : q11EdgeS003G006082P02LogP4 = N3.frac (380296618925550290825352324744253163990251334811686761904151974075661547541594613601) (5490159025710975439138980209053591452683767634024085622275653751789222168920566470986442188641) := rfl
  have hBridge3 : q11EdgeS003G006082P02LogY = N3.frac (-28023043957) (521732769931) := rfl
  have hInt4 : (521732769931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (521732769931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (272205083219873777744761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-28023043957 : Int) * (-28023043957 : Int) * (272205083219873777744761 : Int) = (785290992615954217849 : Int) * 521732769931 * 521732769931 := rfl
  have hBridge8 : (q11EdgeS003G006082P02LogY * q11EdgeS003G006082P02LogY) = N3.frac (785290992615954217849) (272205083219873777744761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G006082P02LogY ^ 2) = (q11EdgeS003G006082P02LogY * q11EdgeS003G006082P02LogY) := pow_two q11EdgeS003G006082P02LogY
  have hBridge10 : (q11EdgeS003G006082P02LogY ^ 2) = N3.frac (785290992615954217849) (272205083219873777744761) := hBridge9.trans hBridge8
  have hInt11 : (5490159025710975439138980209053591452683767634024085622275653751789222168920566470986442188641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (272205083219873777744761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1494449194483997208824356162646043198347324329163698450986095860009601976678217766650871442536525027509976837911459801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (380296618925550290825352324744253163990251334811686761904151974075661547541594613601 : Int) * (785290992615954217849 : Int) * (1494449194483997208824356162646043198347324329163698450986095860009601976678217766650871442536525027509976837911459801 : Int) = (298643509364536668489035965995165085296743455626852423243840057773693958822597428639813821206835332364249 : Int) * 5490159025710975439138980209053591452683767634024085622275653751789222168920566470986442188641 * 272205083219873777744761 := rfl
  have hBridge15 : (q11EdgeS003G006082P02LogP4 * (q11EdgeS003G006082P02LogY ^ 2)) = N3.frac (298643509364536668489035965995165085296743455626852423243840057773693958822597428639813821206835332364249) (1494449194483997208824356162646043198347324329163698450986095860009601976678217766650871442536525027509976837911459801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1494449194483997208824356162646043198347324329163698450986095860009601976678217766650871442536525027509976837911459801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1494449194483997208824356162646043198347324329163698450986095860009601976678217766650871442536525027509976837911459801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (298643509364536668489035965995165085296743455626852423243840057773693958822597428639813821206835332364249 : Int) * 1494449194483997208824356162646043198347324329163698450986095860009601976678217766650871442536525027509976837911459801 = (298643509364536668489035965995165085296743455626852423243840057773693958822597428639813821206835332364249 : Int) * 1494449194483997208824356162646043198347324329163698450986095860009601976678217766650871442536525027509976837911459801 := rfl
  have hBridge19 : (q11EdgeS003G006082P02LogP4 * (q11EdgeS003G006082P02LogY ^ 2)) = q11EdgeS003G006082P02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G006082P02LogY ^ 2) 4 q11EdgeS003G006082P02LogP4 q11EdgeS003G006082P02LogP5 q11EdgeS003G006082P02LogP4_exact hBridge19
theorem q11EdgeS003G006082P02LogP6_exact : (q11EdgeS003G006082P02LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G006082P02LogP6 := by
  have hBridge1 : q11EdgeS003G006082P02LogP6 = N3.frac (234522057907189019244443885517465810103026353668307906564206339219351250621455321407278018455261469515406988943966948765280401) (406796667352389792438613710569392852743167034022139993979206899839517580137888513138791924772862412165544413160358890329835800809315089852561) := rfl
  have hBridge2 : q11EdgeS003G006082P02LogP5 = N3.frac (298643509364536668489035965995165085296743455626852423243840057773693958822597428639813821206835332364249) (1494449194483997208824356162646043198347324329163698450986095860009601976678217766650871442536525027509976837911459801) := rfl
  have hBridge3 : q11EdgeS003G006082P02LogY = N3.frac (-28023043957) (521732769931) := rfl
  have hInt4 : (521732769931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (521732769931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (272205083219873777744761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-28023043957 : Int) * (-28023043957 : Int) * (272205083219873777744761 : Int) = (785290992615954217849 : Int) * 521732769931 * 521732769931 := rfl
  have hBridge8 : (q11EdgeS003G006082P02LogY * q11EdgeS003G006082P02LogY) = N3.frac (785290992615954217849) (272205083219873777744761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G006082P02LogY ^ 2) = (q11EdgeS003G006082P02LogY * q11EdgeS003G006082P02LogY) := pow_two q11EdgeS003G006082P02LogY
  have hBridge10 : (q11EdgeS003G006082P02LogY ^ 2) = N3.frac (785290992615954217849) (272205083219873777744761) := hBridge9.trans hBridge8
  have hInt11 : (1494449194483997208824356162646043198347324329163698450986095860009601976678217766650871442536525027509976837911459801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (272205083219873777744761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (406796667352389792438613710569392852743167034022139993979206899839517580137888513138791924772862412165544413160358890329835800809315089852561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (298643509364536668489035965995165085296743455626852423243840057773693958822597428639813821206835332364249 : Int) * (785290992615954217849 : Int) * (406796667352389792438613710569392852743167034022139993979206899839517580137888513138791924772862412165544413160358890329835800809315089852561 : Int) = (234522057907189019244443885517465810103026353668307906564206339219351250621455321407278018455261469515406988943966948765280401 : Int) * 1494449194483997208824356162646043198347324329163698450986095860009601976678217766650871442536525027509976837911459801 * 272205083219873777744761 := rfl
  have hBridge15 : (q11EdgeS003G006082P02LogP5 * (q11EdgeS003G006082P02LogY ^ 2)) = N3.frac (234522057907189019244443885517465810103026353668307906564206339219351250621455321407278018455261469515406988943966948765280401) (406796667352389792438613710569392852743167034022139993979206899839517580137888513138791924772862412165544413160358890329835800809315089852561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (406796667352389792438613710569392852743167034022139993979206899839517580137888513138791924772862412165544413160358890329835800809315089852561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (406796667352389792438613710569392852743167034022139993979206899839517580137888513138791924772862412165544413160358890329835800809315089852561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (234522057907189019244443885517465810103026353668307906564206339219351250621455321407278018455261469515406988943966948765280401 : Int) * 406796667352389792438613710569392852743167034022139993979206899839517580137888513138791924772862412165544413160358890329835800809315089852561 = (234522057907189019244443885517465810103026353668307906564206339219351250621455321407278018455261469515406988943966948765280401 : Int) * 406796667352389792438613710569392852743167034022139993979206899839517580137888513138791924772862412165544413160358890329835800809315089852561 := rfl
  have hBridge19 : (q11EdgeS003G006082P02LogP5 * (q11EdgeS003G006082P02LogY ^ 2)) = q11EdgeS003G006082P02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G006082P02LogY ^ 2) 5 q11EdgeS003G006082P02LogP5 q11EdgeS003G006082P02LogP6 q11EdgeS003G006082P02LogP5_exact hBridge19
def q11EdgeS003G006082P02LogPositive : QI := ⟨((351505044223 : Rat) / 274877906944), ((703010088447 : Rat) / 549755813888)⟩
theorem q11EdgeS003G006082P02LogPositive_exact : logPos q11EdgeS003G006082P02LogArgument q11EdgeS003G006082P02LogK = q11EdgeS003G006082P02LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G006082P02LogArgument q11EdgeS003G006082P02LogK q11EdgeS003G006082P02LogDown q11EdgeS003G006082P02LogUp q11EdgeS003G006082P02LogY q11EdgeS003G006082P02LogH0 q11EdgeS003G006082P02LogP6 q11EdgeS003G006082P02LogPositive
    q11EdgeS003G006082P02LogDown_exact q11EdgeS003G006082P02LogUp_exact q11EdgeS003G006082P02LogY_exact q11EdgeS003G006082P02LogH0_exact q11EdgeS003G006082P02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G006082P02LogDown = N3.frac (246854862987) (274877906944) := rfl
  have hBridge5 : q11EdgeS003G006082P02LogUp = N3.frac (987419451949) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G006082P02LogY = N3.frac (-28023043957) (521732769931) := rfl
  have hBridge7 : q11EdgeS003G006082P02LogH0 = N3.frac (5183254731368167848666488049638816334007870042907378425688402816368870905151054808447160020657223767161098640780554518668) (5178266458887050328576394103568539682273478800552215132666822154933270849190024561445269548389059220322069743363208210465) := rfl
  have hBridge8 : q11EdgeS003G006082P02LogP6 = N3.frac (234522057907189019244443885517465810103026353668307906564206339219351250621455321407278018455261469515406988943966948765280401) (406796667352389792438613710569392852743167034022139993979206899839517580137888513138791924772862412165544413160358890329835800809315089852561) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (246854862987 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 246854862986 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G006082P02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (521732769931 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 521732769930 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-28023043957 : Int) * 1 < (0 : Int) * 521732769931 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28023043956 rfl
  have hBridge16 : q11EdgeS003G006082P02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G006082P02LogY) = N3.frac (28023043957) (521732769931) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-28023043957) (521732769931))
  have hInt18 : (521732769931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (5178266458887050328576394103568539682273478800552215132666822154933270849190024561445269548389059220322069743363208210465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2701671303035931499394365779594709900141232754071514693564075765836693836617768082216763990137949305873828653135852923440586071527915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-28023043957 : Int) * (5183254731368167848666488049638816334007870042907378425688402816368870905151054808447160020657223767161098640780554518668 : Int) * (2701671303035931499394365779594709900141232754071514693564075765836693836617768082216763990137949305873828653135852923440586071527915 : Int) = (-145250575177458394373735118447843748101352136196336941702699570108227468501506386622030980170690409656740600311006432067468341089276 : Int) * 521732769931 * 5178266458887050328576394103568539682273478800552215132666822154933270849190024561445269548389059220322069743363208210465 := rfl
  have hBridge22 : (q11EdgeS003G006082P02LogY * q11EdgeS003G006082P02LogH0) = N3.frac (-145250575177458394373735118447843748101352136196336941702699570108227468501506386622030980170690409656740600311006432067468341089276) (2701671303035931499394365779594709900141232754071514693564075765836693836617768082216763990137949305873828653135852923440586071527915) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2701671303035931499394365779594709900141232754071514693564075765836693836617768082216763990137949305873828653135852923440586071527915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2701671303035931499394365779594709900141232754071514693564075765836693836617768082216763990137949305873828653135852923440586071527915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-145250575177458394373735118447843748101352136196336941702699570108227468501506386622030980170690409656740600311006432067468341089276 : Int) * (2701671303035931499394365779594709900141232754071514693564075765836693836617768082216763990137949305873828653135852923440586071527915 : Int) = (-290501150354916788747470236895687496202704272392673883405399140216454937003012773244061960341380819313481200622012864134936682178552 : Int) * 1 * 2701671303035931499394365779594709900141232754071514693564075765836693836617768082216763990137949305873828653135852923440586071527915 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G006082P02LogY * q11EdgeS003G006082P02LogH0)) = N3.frac (-290501150354916788747470236895687496202704272392673883405399140216454937003012773244061960341380819313481200622012864134936682178552) (2701671303035931499394365779594709900141232754071514693564075765836693836617768082216763990137949305873828653135852923440586071527915) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (521732769931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (406796667352389792438613710569392852743167034022139993979206899839517580137888513138791924772862412165544413160358890329835800809315089852561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (212239152056461922481408090497083264250606528393776815039027278671818786460110842881568997958800484318683678796755933537846682568653533375732800924143291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (28023043957 : Int) * (234522057907189019244443885517465810103026353668307906564206339219351250621455321407278018455261469515406988943966948765280401 : Int) * (212239152056461922481408090497083264250606528393776815039027278671818786460110842881568997958800484318683678796755933537846682568653533375732800924143291 : Int) = (6572021937619257312594769931875820087761722207576420663459403086761933161187966039107715010891649398158665539921798815204619552653586757 : Int) * 521732769931 * 406796667352389792438613710569392852743167034022139993979206899839517580137888513138791924772862412165544413160358890329835800809315089852561 := rfl
  have hBridge32 : ((-q11EdgeS003G006082P02LogY) * q11EdgeS003G006082P02LogP6) = N3.frac (6572021937619257312594769931875820087761722207576420663459403086761933161187966039107715010891649398158665539921798815204619552653586757) (212239152056461922481408090497083264250606528393776815039027278671818786460110842881568997958800484318683678796755933537846682568653533375732800924143291) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (521732769931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (521732769931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (272205083219873777744761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-28023043957 : Int) * (-28023043957 : Int) * (272205083219873777744761 : Int) = (785290992615954217849 : Int) * 521732769931 * 521732769931 := rfl
  have hBridge37 : (q11EdgeS003G006082P02LogY * q11EdgeS003G006082P02LogY) = N3.frac (785290992615954217849) (272205083219873777744761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G006082P02LogY ^ 2) = (q11EdgeS003G006082P02LogY * q11EdgeS003G006082P02LogY) := pow_two q11EdgeS003G006082P02LogY
  have hBridge39 : (q11EdgeS003G006082P02LogY ^ 2) = N3.frac (785290992615954217849) (272205083219873777744761) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (272205083219873777744761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (272205083219873777744761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 272205083219873777744761 - (785290992615954217849 : Int) * 1) * (272205083219873777744761 : Int) = (271419792227257823526912 : Int) * 1 * 272205083219873777744761 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G006082P02LogY ^ 2)) = N3.frac (271419792227257823526912) (272205083219873777744761) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (212239152056461922481408090497083264250606528393776815039027278671818786460110842881568997958800484318683678796755933537846682568653533375732800924143291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (272205083219873777744761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (211626858221170977288579797640482576952943671172908918436337440554357883656223867571523423214932313462442230241439510899308126349961214299902549711388672 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (271419792227257823526912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (6572021937619257312594769931875820087761722207576420663459403086761933161187966039107715010891649398158665539921798815204619552653586757 : Int) * 272205083219873777744761 * (211626858221170977288579797640482576952943671172908918436337440554357883656223867571523423214932313462442230241439510899308126349961214299902549711388672 : Int) = (6572021937619257312594769931875820087761722207576420663459403086761933161187966039107715010891649398158665539921798815204619552653586757 : Int) * 212239152056461922481408090497083264250606528393776815039027278671818786460110842881568997958800484318683678796755933537846682568653533375732800924143291 * (271419792227257823526912 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G006082P02LogY) * q11EdgeS003G006082P02LogP6) / ((1 : Rat) - (q11EdgeS003G006082P02LogY ^ 2))) = N3.frac (6572021937619257312594769931875820087761722207576420663459403086761933161187966039107715010891649398158665539921798815204619552653586757) (211626858221170977288579797640482576952943671172908918436337440554357883656223867571523423214932313462442230241439510899308126349961214299902549711388672) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (211626858221170977288579797640482576952943671172908918436337440554357883656223867571523423214932313462442230241439510899308126349961214299902549711388672 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (105813429110585488644289898820241288476471835586454459218168720277178941828111933785761711607466156731221115120719755449654063174980607149951274855694336 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (6572021937619257312594769931875820087761722207576420663459403086761933161187966039107715010891649398158665539921798815204619552653586757 : Int) * (105813429110585488644289898820241288476471835586454459218168720277178941828111933785761711607466156731221115120719755449654063174980607149951274855694336 : Int) = (6572021937619257312594769931875820087761722207576420663459403086761933161187966039107715010891649398158665539921798815204619552653586757 : Int) * 1 * 211626858221170977288579797640482576952943671172908918436337440554357883656223867571523423214932313462442230241439510899308126349961214299902549711388672 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G006082P02LogY) * q11EdgeS003G006082P02LogP6) / ((1 : Rat) - (q11EdgeS003G006082P02LogY ^ 2)))) = N3.frac (6572021937619257312594769931875820087761722207576420663459403086761933161187966039107715010891649398158665539921798815204619552653586757) (105813429110585488644289898820241288476471835586454459218168720277178941828111933785761711607466156731221115120719755449654063174980607149951274855694336) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS003G006082P02LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS003G006082P02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS003G006082P02LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G006082P02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((987419451949 : Int) * 274877906944 - (246854862987 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge71 : (q11EdgeS003G006082P02LogUp - q11EdgeS003G006082P02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (987419451948 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (246854862987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 274877906944 * (987419451948 : Int) = (1 : Int) * 1099511627776 * (246854862987 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G006082P02LogUp - q11EdgeS003G006082P02LogDown) / q11EdgeS003G006082P02LogDown) = N3.frac (1) (987419451948) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (2701671303035931499394365779594709900141232754071514693564075765836693836617768082216763990137949305873828653135852923440586071527915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (105813429110585488644289898820241288476471835586454459218168720277178941828111933785761711607466156731221115120719755449654063174980607149951274855694336 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (122214510622726239384154833137378688190324970102354900396984871920141677811469283522554776906623411024560387964431317544350442967102601258193722458326958080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-290501150354916788747470236895687496202704272392673883405399140216454937003012773244061960341380819313481200622012864134936682178552 : Int) * 105813429110585488644289898820241288476471835586454459218168720277178941828111933785761711607466156731221115120719755449654063174980607149951274855694336 - (6572021937619257312594769931875820087761722207576420663459403086761933161187966039107715010891649398158665539921798815204619552653586757 : Int) * 2701671303035931499394365779594709900141232754071514693564075765836693836617768082216763990137949305873828653135852923440586071527915) * (122214510622726239384154833137378688190324970102354900396984871920141677811469283522554776906623411024560387964431317544350442967102601258193722458326958080 : Int) = (-13141293645185157614163491469763716664134944548048654267062994380959941342827198513013800099724019524531565534400512319211810271930835161834313630286236239 : Int) * 2701671303035931499394365779594709900141232754071514693564075765836693836617768082216763990137949305873828653135852923440586071527915 * 105813429110585488644289898820241288476471835586454459218168720277178941828111933785761711607466156731221115120719755449654063174980607149951274855694336 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G006082P02LogY * q11EdgeS003G006082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G006082P02LogY) * q11EdgeS003G006082P02LogP6) / ((1 : Rat) - (q11EdgeS003G006082P02LogY ^ 2))))) = N3.frac (-13141293645185157614163491469763716664134944548048654267062994380959941342827198513013800099724019524531565534400512319211810271930835161834313630286236239) (122214510622726239384154833137378688190324970102354900396984871920141677811469283522554776906623411024560387964431317544350442967102601258193722458326958080) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G006082P02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (122214510622726239384154833137378688190324970102354900396984871920141677811469283522554776906623411024560387964431317544350442967102601258193722458326958080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (11655283987305282534041865648019665545494553575740327872942435447706382542750290252929189386999455549675024792140132669863743111334095121211406942208000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-13141293645185157614163491469763716664134944548048654267062994380959941342827198513013800099724019524531565534400512319211810271930835161834313630286236239 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 122214510622726239384154833137378688190324970102354900396984871920141677811469283522554776906623411024560387964431317544350442967102601258193722458326958080) * (11655283987305282534041865648019665545494553575740327872942435447706382542750290252929189386999455549675024792140132669863743111334095121211406942208000000000000000000000 : Int) = (14904403045475692729938467216817497548542232220275948067772643308022180317929602235869045507797501595439875200823724236505543943643354923126135142145869792954468694736097 : Int) * 122214510622726239384154833137378688190324970102354900396984871920141677811469283522554776906623411024560387964431317544350442967102601258193722458326958080 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G006082P02LogY * q11EdgeS003G006082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G006082P02LogY) * q11EdgeS003G006082P02LogP6) / ((1 : Rat) - (q11EdgeS003G006082P02LogY ^ 2))))) + ((q11EdgeS003G006082P02LogK : Rat) * L2.lo)) = N3.frac (14904403045475692729938467216817497548542232220275948067772643308022180317929602235869045507797501595439875200823724236505543943643354923126135142145869792954468694736097) (11655283987305282534041865648019665545494553575740327872942435447706382542750290252929189386999455549675024792140132669863743111334095121211406942208000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (2701671303035931499394365779594709900141232754071514693564075765836693836617768082216763990137949305873828653135852923440586071527915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (105813429110585488644289898820241288476471835586454459218168720277178941828111933785761711607466156731221115120719755449654063174980607149951274855694336 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (122214510622726239384154833137378688190324970102354900396984871920141677811469283522554776906623411024560387964431317544350442967102601258193722458326958080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-290501150354916788747470236895687496202704272392673883405399140216454937003012773244061960341380819313481200622012864134936682178552 : Int) * 105813429110585488644289898820241288476471835586454459218168720277178941828111933785761711607466156731221115120719755449654063174980607149951274855694336 + (6572021937619257312594769931875820087761722207576420663459403086761933161187966039107715010891649398158665539921798815204619552653586757 : Int) * 2701671303035931499394365779594709900141232754071514693564075765836693836617768082216763990137949305873828653135852923440586071527915) * (122214510622726239384154833137378688190324970102354900396984871920141677811469283522554776906623411024560387964431317544350442967102601258193722458326958080 : Int) = (-13141293645185142432792815569279324570216401914904251537484694879428208751606068092948197755522469185709890374690402572694413052575572039163147000500827569 : Int) * 2701671303035931499394365779594709900141232754071514693564075765836693836617768082216763990137949305873828653135852923440586071527915 * 105813429110585488644289898820241288476471835586454459218168720277178941828111933785761711607466156731221115120719755449654063174980607149951274855694336 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G006082P02LogY * q11EdgeS003G006082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G006082P02LogY) * q11EdgeS003G006082P02LogP6) / ((1 : Rat) - (q11EdgeS003G006082P02LogY ^ 2))))) = N3.frac (-13141293645185142432792815569279324570216401914904251537484694879428208751606068092948197755522469185709890374690402572694413052575572039163147000500827569) (122214510622726239384154833137378688190324970102354900396984871920141677811469283522554776906623411024560387964431317544350442967102601258193722458326958080) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (122214510622726239384154833137378688190324970102354900396984871920141677811469283522554776906623411024560387964431317544350442967102601258193722458326958080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (987419451948 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (122214510622726239384154833137378688190324970102354900396984871920141677811469283522554776906623411024560387964431317544350442967102601258193722458326958080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-13141293645185142432792815569279324570216401914904251537484694879428208751606068092948197755522469185709890374690402572694413052575572039163147000500827569 : Int) * 987419451948 + (1 : Int) * 122214510622726239384154833137378688190324970102354900396984871920141677811469283522554776906623411024560387964431317544350442967102601258193722458326958080) * (122214510622726239384154833137378688190324970102354900396984871920141677811469283522554776906623411024560387964431317544350442967102601258193722458326958080 : Int) = (-13141293645061370807287951235382844092029513134576635319246175770585102969262230715827791556422377020156898814186573295174133413628976743416101542622770609 : Int) * 122214510622726239384154833137378688190324970102354900396984871920141677811469283522554776906623411024560387964431317544350442967102601258193722458326958080 * 987419451948 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G006082P02LogY * q11EdgeS003G006082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G006082P02LogY) * q11EdgeS003G006082P02LogP6) / ((1 : Rat) - (q11EdgeS003G006082P02LogY ^ 2))))) + ((q11EdgeS003G006082P02LogUp - q11EdgeS003G006082P02LogDown) / q11EdgeS003G006082P02LogDown)) = N3.frac (-13141293645061370807287951235382844092029513134576635319246175770585102969262230715827791556422377020156898814186573295174133413628976743416101542622770609) (122214510622726239384154833137378688190324970102354900396984871920141677811469283522554776906623411024560387964431317544350442967102601258193722458326958080) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G006082P02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (122214510622726239384154833137378688190324970102354900396984871920141677811469283522554776906623411024560387964431317544350442967102601258193722458326958080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (11655283987305282534041865648019665545494553575740327872942435447706382542750290252929189386999455549675024792140132669863743111334095121211406942208000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-13141293645061370807287951235382844092029513134576635319246175770585102969262230715827791556422377020156898814186573295174133413628976743416101542622770609 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 122214510622726239384154833137378688190324970102354900396984871920141677811469283522554776906623411024560387964431317544350442967102601258193722458326958080) * (11655283987305282534041865648019665545494553575740327872942435447706382542750290252929189386999455549675024792140132669863743111334095121211406942208000000000000000000000 : Int) = (14904403045487497959804492116836792769000619698126554635555757603083248678673977230244874431874018802720966535550743150355069169686171185705758648081316611546195707839263 : Int) * 122214510622726239384154833137378688190324970102354900396984871920141677811469283522554776906623411024560387964431317544350442967102601258193722458326958080 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G006082P02LogY * q11EdgeS003G006082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G006082P02LogY) * q11EdgeS003G006082P02LogP6) / ((1 : Rat) - (q11EdgeS003G006082P02LogY ^ 2))))) + ((q11EdgeS003G006082P02LogUp - q11EdgeS003G006082P02LogDown) / q11EdgeS003G006082P02LogDown)) + ((q11EdgeS003G006082P02LogK : Rat) * L2.hi)) = N3.frac (14904403045487497959804492116836792769000619698126554635555757603083248678673977230244874431874018802720966535550743150355069169686171185705758648081316611546195707839263) (11655283987305282534041865648019665545494553575740327872942435447706382542750290252929189386999455549675024792140132669863743111334095121211406942208000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (11655283987305282534041865648019665545494553575740327872942435447706382542750290252929189386999455549675024792140132669863743111334095121211406942208000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1406020176892 : Int) * 11655283987305282534041865648019665545494553575740327872942435447706382542750290252929189386999455549675024792140132669863743111334095121211406942208000000000000000000000 ≤ (14904403045475692729938467216817497548542232220275948067772643308022180317929602235869045507797501595439875200823724236505543943643354923126135142145869792954468694736097 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3082234816271307719110692145629432211215336125739821568281642044182298928741037190707942726284749436633063584585096588392707095703626497073456629179970802520055215030272 rfl
  have hInt115 : (14904403045475692729938467216817497548542232220275948067772643308022180317929602235869045507797501595439875200823724236505543943643354923126135142145869792954468694736097 : Int) * 1099511627776 < ((1406020176892 : Int)+1) * 11655283987305282534041865648019665545494553575740327872942435447706382542750290252929189386999455549675024792140132669863743111334095121211406942208000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8573049171033974814931173502390233334279217450000506304660793403524083614009253062221246660714706113041961207555036081471036015630468624137950313028029197479944784969727 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G006082P02LogY * q11EdgeS003G006082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G006082P02LogY) * q11EdgeS003G006082P02LogP6) / ((1 : Rat) - (q11EdgeS003G006082P02LogY ^ 2))))) + ((q11EdgeS003G006082P02LogK : Rat) * L2.lo))) = N3.frac (1406020176892) 1099511627776 := root129_rdn_cert (1406020176892 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (11655283987305282534041865648019665545494553575740327872942435447706382542750290252929189386999455549675024792140132669863743111334095121211406942208000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1406020176894 : Int)-1) * 11655283987305282534041865648019665545494553575740327872942435447706382542750290252929189386999455549675024792140132669863743111334095121211406942208000000000000000000000 < (14904403045487497959804492116836792769000619698126554635555757603083248678673977230244874431874018802720966535550743150355069169686171185705758648081316611546195707839263 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4406938335228913403831768152108159309376355642167971984589237244135645487909252358452905493791626518391081367075955529640219924576009196177178774642318946612584894169087 rfl
  have hInt119 : (14904403045487497959804492116836792769000619698126554635555757603083248678673977230244874431874018802720966535550743150355069169686171185705758648081316611546195707839263 : Int) * 1099511627776 ≤ (1406020176894 : Int) * 11655283987305282534041865648019665545494553575740327872942435447706382542750290252929189386999455549675024792140132669863743111334095121211406942208000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7248345652076369130210097495911506236118197933572355888353198203570737054841037894476283893207829031283943425064177140223523186758085925034228167565681053387415105830912 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G006082P02LogY * q11EdgeS003G006082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G006082P02LogY) * q11EdgeS003G006082P02LogP6) / ((1 : Rat) - (q11EdgeS003G006082P02LogY ^ 2))))) + ((q11EdgeS003G006082P02LogUp - q11EdgeS003G006082P02LogDown) / q11EdgeS003G006082P02LogDown)) + ((q11EdgeS003G006082P02LogK : Rat) * L2.hi))) = N3.frac (1406020176894) 1099511627776 := root129_rup_cert (1406020176894 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G006082P02LogPositive.lo = N3.frac (351505044223) (274877906944) := rfl
  have hBridge122 : q11EdgeS003G006082P02LogPositive.hi = N3.frac (703010088447) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1406020176892 : Int) * 274877906944 = (351505044223 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G006082P02LogY * q11EdgeS003G006082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G006082P02LogY) * q11EdgeS003G006082P02LogP6) / ((1 : Rat) - (q11EdgeS003G006082P02LogY ^ 2))))) + ((q11EdgeS003G006082P02LogK : Rat) * L2.lo))) = q11EdgeS003G006082P02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1406020176894 : Int) * 549755813888 = (703010088447 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G006082P02LogY * q11EdgeS003G006082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G006082P02LogY) * q11EdgeS003G006082P02LogP6) / ((1 : Rat) - (q11EdgeS003G006082P02LogY ^ 2))))) + ((q11EdgeS003G006082P02LogUp - q11EdgeS003G006082P02LogDown) / q11EdgeS003G006082P02LogDown)) + ((q11EdgeS003G006082P02LogK : Rat) * L2.hi))) = q11EdgeS003G006082P02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G006082P02LogValue : QI := ⟨((351505044223 : Rat) / 274877906944), ((703010088447 : Rat) / 549755813888)⟩
theorem q11EdgeS003G006082P02LogValue_exact : logI q11EdgeS003G006082P02LogArgument = q11EdgeS003G006082P02LogValue := by
  refine q11LogI082_exact q11EdgeS003G006082P02LogArgument q11EdgeS003G006082P02LogK q11EdgeS003G006082P02LogPositive q11EdgeS003G006082P02LogValue q11EdgeS003G006082P02LogK_exact q11EdgeS003G006082P02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G006082P02LogArgument = N3.frac (91514805131518276381412179967067040587216041) (25475898858682115980209165386272176025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25475898858682115980209165386272176025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25475898858682115980209165386272176024999999 rfl
  have hInt7 : (0 : Int) * 25475898858682115980209165386272176025000000 < (91514805131518276381412179967067040587216041 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 91514805131518276381412179967067040587216040 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G006082P02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G006082P02LogPositive.lo = N3.frac (351505044223) (274877906944) := rfl
  have hBridge10 : q11EdgeS003G006082P02LogPositive.hi = N3.frac (703010088447) (549755813888) := rfl
  have hBridge11 : q11EdgeS003G006082P02LogValue.lo = N3.frac (351505044223) (274877906944) := rfl
  have hBridge12 : q11EdgeS003G006082P02LogValue.hi = N3.frac (703010088447) (549755813888) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (351505044223 : Int) * 274877906944 = (351505044223 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS003G006082P02LogPositive.lo = q11EdgeS003G006082P02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (703010088447 : Int) * 549755813888 = (703010088447 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS003G006082P02LogPositive.hi = q11EdgeS003G006082P02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G006082P02AtanMagnitude : Rat := ((9501202928191262204429 : Rat) / 1114427229050000000000)
def q11EdgeS003G006082P02AtanReduced : Rat := ((1114427229050000000000 : Rat) / 9501202928191262204429)
def q11EdgeS003G006082P02AtanRatio : Rat := ((1114427229050000000000 : Rat) / 9501202928191262204429)
def q11EdgeS003G006082P02AtanDown : Rat := ((128965322171 : Rat) / 1099511627776)
def q11EdgeS003G006082P02AtanUp : Rat := ((32241330543 : Rat) / 274877906944)
def q11EdgeS003G006082P02AtanIndex : Nat := 0
theorem q11EdgeS003G006082P02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G006082P02AtanArgument = q11EdgeS003G006082P02AtanMagnitude := by
  have hBridge1 : q11EdgeS003G006082P02AtanArgument = N3.frac (9501202928191262204429) (1114427229050000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1114427229050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1114427229049999999999 rfl
  have hInt5 : (0 : Int) * 1114427229050000000000 ≤ (9501202928191262204429 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9501202928191262204429 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G006082P02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G006082P02AtanMagnitude = N3.frac (9501202928191262204429) (1114427229050000000000) := rfl
  have hInt8 : (1114427229050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1114427229050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (9501202928191262204429 : Int) * 1114427229050000000000 = (9501202928191262204429 : Int) * 1114427229050000000000 := rfl
  have hBridge11 : q11EdgeS003G006082P02AtanArgument = q11EdgeS003G006082P02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G006082P02AtanReduced_exact : q11AtanPArg082 q11EdgeS003G006082P02AtanMagnitude = q11EdgeS003G006082P02AtanReduced := by
  have hBridge1 : q11EdgeS003G006082P02AtanMagnitude = N3.frac (9501202928191262204429) (1114427229050000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1114427229050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1114427229049999999999 rfl
  have hInt5 : (1 : Int) * 1114427229050000000000 < (9501202928191262204429 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8386775699141262204428 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G006082P02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1114427229050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (9501202928191262204429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (9501202928191262204429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1114427229050000000000 * (9501202928191262204429 : Int) = (1114427229050000000000 : Int) * 1 * (9501202928191262204429 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G006082P02AtanMagnitude) = N3.frac (1114427229050000000000) (9501202928191262204429) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G006082P02AtanReduced = N3.frac (1114427229050000000000) (9501202928191262204429) := rfl
  have hInt14 : (9501202928191262204429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9501202928191262204429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1114427229050000000000 : Int) * 9501202928191262204429 = (1114427229050000000000 : Int) * 9501202928191262204429 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G006082P02AtanMagnitude) = q11EdgeS003G006082P02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G006082P02AtanIndex_exact : atIdx q11EdgeS003G006082P02AtanReduced = q11EdgeS003G006082P02AtanIndex := by
  have hBridge1 : q11EdgeS003G006082P02AtanReduced = N3.frac (1114427229050000000000) (9501202928191262204429) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (9501202928191262204429 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9501202928191262204428 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (1114427229050000000000 : Int) * 8 < (1 : Int) * 9501202928191262204429 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 585785095791262204428 rfl
  have hBridge13 : q11EdgeS003G006082P02AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS003G006082P02AtanIndex]
theorem q11EdgeS003G006082P02AtanRatio_exact : (q11EdgeS003G006082P02AtanReduced - (q11EdgeS003G006082P02AtanIndex : Rat) / 4) / (1 + q11EdgeS003G006082P02AtanReduced * ((q11EdgeS003G006082P02AtanIndex : Rat) / 4)) = q11EdgeS003G006082P02AtanRatio := by
  have hBridge1 : q11EdgeS003G006082P02AtanReduced = N3.frac (1114427229050000000000) (9501202928191262204429) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS003G006082P02AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS003G006082P02AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS003G006082P02AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G006082P02AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (9501202928191262204429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9501202928191262204429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1114427229050000000000 : Int) * 1 - (0 : Int) * 9501202928191262204429) * (9501202928191262204429 : Int) = (1114427229050000000000 : Int) * 9501202928191262204429 * 1 := rfl
  have hBridge16 : (q11EdgeS003G006082P02AtanReduced - ((q11EdgeS003G006082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (1114427229050000000000) (9501202928191262204429) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (9501202928191262204429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1114427229050000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 9501202928191262204429 * 1 := rfl
  have hBridge22 : (q11EdgeS003G006082P02AtanReduced * ((q11EdgeS003G006082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G006082P02AtanReduced * ((q11EdgeS003G006082P02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (9501202928191262204429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9501202928191262204429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1114427229050000000000 : Int) * 1 * (9501202928191262204429 : Int) = (1114427229050000000000 : Int) * 9501202928191262204429 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G006082P02AtanReduced - ((q11EdgeS003G006082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G006082P02AtanReduced * ((q11EdgeS003G006082P02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (1114427229050000000000) (9501202928191262204429) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G006082P02AtanRatio = N3.frac (1114427229050000000000) (9501202928191262204429) := rfl
  have hInt35 : (9501202928191262204429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (9501202928191262204429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (1114427229050000000000 : Int) * 9501202928191262204429 = (1114427229050000000000 : Int) * 9501202928191262204429 := rfl
  have hBridge38 : ((q11EdgeS003G006082P02AtanReduced - ((q11EdgeS003G006082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G006082P02AtanReduced * ((q11EdgeS003G006082P02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G006082P02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G006082P02AtanDown_exact : rdn q11EdgeS003G006082P02AtanRatio = q11EdgeS003G006082P02AtanDown := by
  have hBridge1 : q11EdgeS003G006082P02AtanRatio = N3.frac (1114427229050000000000) (9501202928191262204429) := rfl
  have hInt2 : 0 < (9501202928191262204429 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (128965322171 : Int) * 9501202928191262204429 ≤ (1114427229050000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4427985591478351904641 rfl
  have hInt4 : (1114427229050000000000 : Int) * 1099511627776 < ((128965322171 : Int)+1) * 9501202928191262204429 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5073217336712910299787 rfl
  have hBridge5 : (rdn q11EdgeS003G006082P02AtanRatio) = N3.frac (128965322171) 1099511627776 := root129_rdn_cert (128965322171 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G006082P02AtanDown = N3.frac (128965322171) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (128965322171 : Int) * 1099511627776 = (128965322171 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G006082P02AtanRatio) = q11EdgeS003G006082P02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G006082P02AtanUp_exact : rup q11EdgeS003G006082P02AtanRatio = q11EdgeS003G006082P02AtanUp := by
  have hBridge1 : q11EdgeS003G006082P02AtanRatio = N3.frac (1114427229050000000000) (9501202928191262204429) := rfl
  have hInt2 : 0 < (9501202928191262204429 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((128965322172 : Int)-1) * 9501202928191262204429 < (1114427229050000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4427985591478351904640 rfl
  have hInt4 : (1114427229050000000000 : Int) * 1099511627776 ≤ (128965322172 : Int) * 9501202928191262204429 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5073217336712910299788 rfl
  have hBridge5 : (rup q11EdgeS003G006082P02AtanRatio) = N3.frac (128965322172) 1099511627776 := root129_rup_cert (128965322172 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G006082P02AtanUp = N3.frac (32241330543) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (128965322172 : Int) * 274877906944 = (32241330543 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G006082P02AtanRatio) = q11EdgeS003G006082P02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G006082P02AtanH0 : Rat := ((1272399840235672413619222430607770955178699870726267919216152973342255982575478090086035235140539966198872883654580249658299 : Rat) / (495 * 2 ^ 400))
def q11EdgeS003G006082P02AtanH1 : Rat := ((349556904069447675724089441635571808873460781810823325468077530052086102206215723037085454781258381 : Rat) / (495 * 2 ^ 320))
def q11EdgeS003G006082P02AtanH2 : Rat := ((173217138521228000108520168307811318014231402658203923482313652762714193899 : Rat) / (495 * 2 ^ 240))
def q11EdgeS003G006082P02AtanH3 : Rat := ((143157856652710933720614348306486254767812992447695 : Rat) / (693 * 2 ^ 160))
def q11EdgeS003G006082P02AtanH4 : Rat := ((13148495526856892504388767 : Rat) / (99 * 2 ^ 80))
def q11EdgeS003G006082P02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G006082P02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G006082P02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G006082P02AtanP1 : Rat := ((16632054322669824153241 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G006082P02AtanP2 : Rat := ((276625230992239983090232593111469022650804081 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G006082P02AtanP3 : Rat := ((4600845868884023620331583093160154991127051339793964774783612176521 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G006082P02AtanP4 : Rat := ((76521518421510128059603587688818130375389578322868099453882160537949539268903515846254561 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G006082P02AtanP5 : Rat := ((1272710051239736104441906928674543023883746014961359950723477801477129072327803116118873034496507928863159182201 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G006082P02AtanP6 : Rat := ((21167782709227186266415427489433275279135363897133917245122727041255905575274566698109604686202985120786586829122335785699978863663441 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G006082P02AtanH6_exact : hsum (-q11EdgeS003G006082P02AtanDown ^ 2) 6 0 = q11EdgeS003G006082P02AtanH6 := by
  have hBridge1 : q11EdgeS003G006082P02AtanDown = N3.frac (128965322171) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (128965322171 : Int) * (128965322171 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16632054322669824153241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G006082P02AtanDown * q11EdgeS003G006082P02AtanDown) = N3.frac (16632054322669824153241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G006082P02AtanDown ^ 2) = (q11EdgeS003G006082P02AtanDown * q11EdgeS003G006082P02AtanDown) := pow_two q11EdgeS003G006082P02AtanDown
  have hBridge8 : (q11EdgeS003G006082P02AtanDown ^ 2) = N3.frac (16632054322669824153241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G006082P02AtanDown ^ 2)) = N3.frac (-16632054322669824153241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (16632054322669824153241) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G006082P02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G006082P02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G006082P02AtanH5_exact : hsum (-q11EdgeS003G006082P02AtanDown ^ 2) 5 1 = q11EdgeS003G006082P02AtanH5 := by
  have hBridge1 : q11EdgeS003G006082P02AtanDown = N3.frac (128965322171) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (128965322171 : Int) * (128965322171 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16632054322669824153241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G006082P02AtanDown * q11EdgeS003G006082P02AtanDown) = N3.frac (16632054322669824153241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G006082P02AtanDown ^ 2) = (q11EdgeS003G006082P02AtanDown * q11EdgeS003G006082P02AtanDown) := pow_two q11EdgeS003G006082P02AtanDown
  have hBridge8 : (q11EdgeS003G006082P02AtanDown ^ 2) = N3.frac (16632054322669824153241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G006082P02AtanDown ^ 2)) = N3.frac (-16632054322669824153241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (16632054322669824153241) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G006082P02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G006082P02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-16632054322669824153241 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G006082P02AtanDown ^ 2)) * q11EdgeS003G006082P02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G006082P02AtanDown ^ 2)) * q11EdgeS003G006082P02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G006082P02AtanDown ^ 2)) * q11EdgeS003G006082P02AtanH6)) = q11EdgeS003G006082P02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G006082P02AtanDown ^ 2) 5 0 q11EdgeS003G006082P02AtanH6 q11EdgeS003G006082P02AtanH5 q11EdgeS003G006082P02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_fd64b91184e6e13a : q11EdgeS003G006082P02AtanH4 = N3.frac (13148495526856892504388767) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G006082P02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G006082P02AtanH4_exact : hsum (-q11EdgeS003G006082P02AtanDown ^ 2) 4 2 = q11EdgeS003G006082P02AtanH4 := by
  have hBridge1 : q11EdgeS003G006082P02AtanDown = N3.frac (128965322171) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (128965322171 : Int) * (128965322171 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16632054322669824153241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G006082P02AtanDown * q11EdgeS003G006082P02AtanDown) = N3.frac (16632054322669824153241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G006082P02AtanDown ^ 2) = (q11EdgeS003G006082P02AtanDown * q11EdgeS003G006082P02AtanDown) := pow_two q11EdgeS003G006082P02AtanDown
  have hBridge8 : (q11EdgeS003G006082P02AtanDown ^ 2) = N3.frac (16632054322669824153241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G006082P02AtanDown ^ 2)) = N3.frac (-16632054322669824153241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (16632054322669824153241) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G006082P02AtanH4 = N3.frac (13148495526856892504388767) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_fd64b91184e6e13a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G006082P02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-16632054322669824153241 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-16632054322669824153241 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G006082P02AtanDown ^ 2)) * q11EdgeS003G006082P02AtanH5) = N3.frac (-16632054322669824153241) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-16632054322669824153241 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13148495526856892504388767 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G006082P02AtanDown ^ 2)) * q11EdgeS003G006082P02AtanH5)) = N3.frac (13148495526856892504388767) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13148495526856892504388767 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13148495526856892504388767 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G006082P02AtanDown ^ 2)) * q11EdgeS003G006082P02AtanH5)) = q11EdgeS003G006082P02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G006082P02AtanDown ^ 2) 4 1 q11EdgeS003G006082P02AtanH5 q11EdgeS003G006082P02AtanH4 q11EdgeS003G006082P02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_bc0ed6ecaad9169e : q11EdgeS003G006082P02AtanH3 = N3.frac (143157856652710933720614348306486254767812992447695) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G006082P02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G006082P02AtanH3_exact : hsum (-q11EdgeS003G006082P02AtanDown ^ 2) 3 3 = q11EdgeS003G006082P02AtanH3 := by
  have hBridge1 : q11EdgeS003G006082P02AtanDown = N3.frac (128965322171) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (128965322171 : Int) * (128965322171 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16632054322669824153241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G006082P02AtanDown * q11EdgeS003G006082P02AtanDown) = N3.frac (16632054322669824153241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G006082P02AtanDown ^ 2) = (q11EdgeS003G006082P02AtanDown * q11EdgeS003G006082P02AtanDown) := pow_two q11EdgeS003G006082P02AtanDown
  have hBridge8 : (q11EdgeS003G006082P02AtanDown ^ 2) = N3.frac (16632054322669824153241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G006082P02AtanDown ^ 2)) = N3.frac (-16632054322669824153241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (16632054322669824153241) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G006082P02AtanH3 = N3.frac (143157856652710933720614348306486254767812992447695) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_bc0ed6ecaad9169e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G006082P02AtanH4 = N3.frac (13148495526856892504388767) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_fd64b91184e6e13a
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-16632054322669824153241 : Int) * (13148495526856892504388767 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-218686491864065025935778590346537739732047043847 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G006082P02AtanDown ^ 2)) * q11EdgeS003G006082P02AtanH4) = N3.frac (-218686491864065025935778590346537739732047043847) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-218686491864065025935778590346537739732047043847 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143157856652710933720614348306486254767812992447695 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G006082P02AtanDown ^ 2)) * q11EdgeS003G006082P02AtanH4)) = N3.frac (143157856652710933720614348306486254767812992447695) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143157856652710933720614348306486254767812992447695 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143157856652710933720614348306486254767812992447695 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G006082P02AtanDown ^ 2)) * q11EdgeS003G006082P02AtanH4)) = q11EdgeS003G006082P02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G006082P02AtanDown ^ 2) 3 2 q11EdgeS003G006082P02AtanH4 q11EdgeS003G006082P02AtanH3 q11EdgeS003G006082P02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_b92c7cae932fcf9e : q11EdgeS003G006082P02AtanH2 = N3.frac (173217138521228000108520168307811318014231402658203923482313652762714193899) (((495 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G006082P02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G006082P02AtanH2_exact : hsum (-q11EdgeS003G006082P02AtanDown ^ 2) 2 4 = q11EdgeS003G006082P02AtanH2 := by
  have hBridge1 : q11EdgeS003G006082P02AtanDown = N3.frac (128965322171) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (128965322171 : Int) * (128965322171 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16632054322669824153241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G006082P02AtanDown * q11EdgeS003G006082P02AtanDown) = N3.frac (16632054322669824153241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G006082P02AtanDown ^ 2) = (q11EdgeS003G006082P02AtanDown * q11EdgeS003G006082P02AtanDown) := pow_two q11EdgeS003G006082P02AtanDown
  have hBridge8 : (q11EdgeS003G006082P02AtanDown ^ 2) = N3.frac (16632054322669824153241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G006082P02AtanDown ^ 2)) = N3.frac (-16632054322669824153241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (16632054322669824153241) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G006082P02AtanH2 = N3.frac (173217138521228000108520168307811318014231402658203923482313652762714193899) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_b92c7cae932fcf9e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G006082P02AtanH3 = N3.frac (143157856652710933720614348306486254767812992447695) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_bc0ed6ecaad9169e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-16632054322669824153241 : Int) * (143157856652710933720614348306486254767812992447695 : Int) * (((99 * 2 ^ 240 : Nat) : Int) : Int) = (-340144178366409704045256853147523010537900626496470674345072233051032785 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G006082P02AtanDown ^ 2)) * q11EdgeS003G006082P02AtanH3) = N3.frac (-340144178366409704045256853147523010537900626496470674345072233051032785) (((99 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 240 : Nat) : Int) + (-340144178366409704045256853147523010537900626496470674345072233051032785 : Int) * 5) * (((495 * 2 ^ 240 : Nat) : Int) : Int) = (173217138521228000108520168307811318014231402658203923482313652762714193899 : Int) * 5 * ((99 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G006082P02AtanDown ^ 2)) * q11EdgeS003G006082P02AtanH3)) = N3.frac (173217138521228000108520168307811318014231402658203923482313652762714193899) (((495 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (173217138521228000108520168307811318014231402658203923482313652762714193899 : Int) * ((495 * 2 ^ 240 : Nat) : Int) = (173217138521228000108520168307811318014231402658203923482313652762714193899 : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G006082P02AtanDown ^ 2)) * q11EdgeS003G006082P02AtanH3)) = q11EdgeS003G006082P02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G006082P02AtanDown ^ 2) 2 3 q11EdgeS003G006082P02AtanH3 q11EdgeS003G006082P02AtanH2 q11EdgeS003G006082P02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_0db442ee059581fa : q11EdgeS003G006082P02AtanH1 = N3.frac (349556904069447675724089441635571808873460781810823325468077530052086102206215723037085454781258381) (((495 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G006082P02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G006082P02AtanH1_exact : hsum (-q11EdgeS003G006082P02AtanDown ^ 2) 1 5 = q11EdgeS003G006082P02AtanH1 := by
  have hBridge1 : q11EdgeS003G006082P02AtanDown = N3.frac (128965322171) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (128965322171 : Int) * (128965322171 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16632054322669824153241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G006082P02AtanDown * q11EdgeS003G006082P02AtanDown) = N3.frac (16632054322669824153241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G006082P02AtanDown ^ 2) = (q11EdgeS003G006082P02AtanDown * q11EdgeS003G006082P02AtanDown) := pow_two q11EdgeS003G006082P02AtanDown
  have hBridge8 : (q11EdgeS003G006082P02AtanDown ^ 2) = N3.frac (16632054322669824153241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G006082P02AtanDown ^ 2)) = N3.frac (-16632054322669824153241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (16632054322669824153241) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G006082P02AtanH1 = N3.frac (349556904069447675724089441635571808873460781810823325468077530052086102206215723037085454781258381) (((495 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_0db442ee059581fa
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G006082P02AtanH2 = N3.frac (173217138521228000108520168307811318014231402658203923482313652762714193899) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_b92c7cae932fcf9e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-16632054322669824153241 : Int) * (173217138521228000108520168307811318014231402658203923482313652762714193899 : Int) * (((495 * 2 ^ 320 : Nat) : Int) : Int) = (-2880956857502487871089139882404290035985464378024381573184335238580152547589967716703289563276659 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G006082P02AtanDown ^ 2)) * q11EdgeS003G006082P02AtanH2) = N3.frac (-2880956857502487871089139882404290035985464378024381573184335238580152547589967716703289563276659) (((495 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 320 : Nat) : Int) + (-2880956857502487871089139882404290035985464378024381573184335238580152547589967716703289563276659 : Int) * 3) * (((495 * 2 ^ 320 : Nat) : Int) : Int) = (349556904069447675724089441635571808873460781810823325468077530052086102206215723037085454781258381 : Int) * 3 * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G006082P02AtanDown ^ 2)) * q11EdgeS003G006082P02AtanH2)) = N3.frac (349556904069447675724089441635571808873460781810823325468077530052086102206215723037085454781258381) (((495 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (349556904069447675724089441635571808873460781810823325468077530052086102206215723037085454781258381 : Int) * ((495 * 2 ^ 320 : Nat) : Int) = (349556904069447675724089441635571808873460781810823325468077530052086102206215723037085454781258381 : Int) * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G006082P02AtanDown ^ 2)) * q11EdgeS003G006082P02AtanH2)) = q11EdgeS003G006082P02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G006082P02AtanDown ^ 2) 1 4 q11EdgeS003G006082P02AtanH2 q11EdgeS003G006082P02AtanH1 q11EdgeS003G006082P02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_3e825553dcd2671e : q11EdgeS003G006082P02AtanH0 = N3.frac (1272399840235672413619222430607770955178699870726267919216152973342255982575478090086035235140539966198872883654580249658299) (((495 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G006082P02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G006082P02AtanH0_exact : hsum (-q11EdgeS003G006082P02AtanDown ^ 2) 0 6 = q11EdgeS003G006082P02AtanH0 := by
  have hBridge1 : q11EdgeS003G006082P02AtanDown = N3.frac (128965322171) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (128965322171 : Int) * (128965322171 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16632054322669824153241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G006082P02AtanDown * q11EdgeS003G006082P02AtanDown) = N3.frac (16632054322669824153241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G006082P02AtanDown ^ 2) = (q11EdgeS003G006082P02AtanDown * q11EdgeS003G006082P02AtanDown) := pow_two q11EdgeS003G006082P02AtanDown
  have hBridge8 : (q11EdgeS003G006082P02AtanDown ^ 2) = N3.frac (16632054322669824153241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G006082P02AtanDown ^ 2)) = N3.frac (-16632054322669824153241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (16632054322669824153241) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G006082P02AtanH0 = N3.frac (1272399840235672413619222430607770955178699870726267919216152973342255982575478090086035235140539966198872883654580249658299) (((495 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_3e825553dcd2671e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G006082P02AtanH1 = N3.frac (349556904069447675724089441635571808873460781810823325468077530052086102206215723037085454781258381) (((495 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_0db442ee059581fa
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-16632054322669824153241 : Int) * (349556904069447675724089441635571808873460781810823325468077530052086102206215723037085454781258381 : Int) * (((495 * 2 ^ 400 : Nat) : Int) : Int) = (-5813849417347338260457559533719922614504496724197719635023408145364590322858301255639214733128260361899186471929759562821 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G006082P02AtanDown ^ 2)) * q11EdgeS003G006082P02AtanH1) = N3.frac (-5813849417347338260457559533719922614504496724197719635023408145364590322858301255639214733128260361899186471929759562821) (((495 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 400 : Nat) : Int) + (-5813849417347338260457559533719922614504496724197719635023408145364590322858301255639214733128260361899186471929759562821 : Int) * 1) * (((495 * 2 ^ 400 : Nat) : Int) : Int) = (1272399840235672413619222430607770955178699870726267919216152973342255982575478090086035235140539966198872883654580249658299 : Int) * 1 * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G006082P02AtanDown ^ 2)) * q11EdgeS003G006082P02AtanH1)) = N3.frac (1272399840235672413619222430607770955178699870726267919216152973342255982575478090086035235140539966198872883654580249658299) (((495 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1272399840235672413619222430607770955178699870726267919216152973342255982575478090086035235140539966198872883654580249658299 : Int) * ((495 * 2 ^ 400 : Nat) : Int) = (1272399840235672413619222430607770955178699870726267919216152973342255982575478090086035235140539966198872883654580249658299 : Int) * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G006082P02AtanDown ^ 2)) * q11EdgeS003G006082P02AtanH1)) = q11EdgeS003G006082P02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G006082P02AtanDown ^ 2) 0 5 q11EdgeS003G006082P02AtanH1 q11EdgeS003G006082P02AtanH0 q11EdgeS003G006082P02AtanH1_exact hBridge33
theorem q11EdgeS003G006082P02AtanP0_exact : (q11EdgeS003G006082P02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G006082P02AtanP0 := by
  have hBridge1 : q11EdgeS003G006082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G006082P02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_dbaddba19868ee7b : q11EdgeS003G006082P02AtanP1 = N3.frac (16632054322669824153241) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G006082P02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G006082P02AtanP1_exact : (q11EdgeS003G006082P02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G006082P02AtanP1 := by
  have hBridge1 : q11EdgeS003G006082P02AtanP1 = N3.frac (16632054322669824153241) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_dbaddba19868ee7b
  have hBridge2 : q11EdgeS003G006082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G006082P02AtanDown = N3.frac (128965322171) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (128965322171 : Int) * (128965322171 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16632054322669824153241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G006082P02AtanDown * q11EdgeS003G006082P02AtanDown) = N3.frac (16632054322669824153241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G006082P02AtanDown ^ 2) = (q11EdgeS003G006082P02AtanDown * q11EdgeS003G006082P02AtanDown) := pow_two q11EdgeS003G006082P02AtanDown
  have hBridge10 : (q11EdgeS003G006082P02AtanDown ^ 2) = N3.frac (16632054322669824153241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (16632054322669824153241 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16632054322669824153241 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G006082P02AtanP0 * (q11EdgeS003G006082P02AtanDown ^ 2)) = N3.frac (16632054322669824153241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (16632054322669824153241 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (16632054322669824153241 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G006082P02AtanP0 * (q11EdgeS003G006082P02AtanDown ^ 2)) = q11EdgeS003G006082P02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G006082P02AtanDown ^ 2) 0 q11EdgeS003G006082P02AtanP0 q11EdgeS003G006082P02AtanP1 q11EdgeS003G006082P02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_a69ebce077d21625 : q11EdgeS003G006082P02AtanP2 = N3.frac (276625230992239983090232593111469022650804081) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G006082P02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G006082P02AtanP2_exact : (q11EdgeS003G006082P02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G006082P02AtanP2 := by
  have hBridge1 : q11EdgeS003G006082P02AtanP2 = N3.frac (276625230992239983090232593111469022650804081) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_a69ebce077d21625
  have hBridge2 : q11EdgeS003G006082P02AtanP1 = N3.frac (16632054322669824153241) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_dbaddba19868ee7b
  have hBridge3 : q11EdgeS003G006082P02AtanDown = N3.frac (128965322171) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (128965322171 : Int) * (128965322171 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16632054322669824153241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G006082P02AtanDown * q11EdgeS003G006082P02AtanDown) = N3.frac (16632054322669824153241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G006082P02AtanDown ^ 2) = (q11EdgeS003G006082P02AtanDown * q11EdgeS003G006082P02AtanDown) := pow_two q11EdgeS003G006082P02AtanDown
  have hBridge10 : (q11EdgeS003G006082P02AtanDown ^ 2) = N3.frac (16632054322669824153241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (16632054322669824153241 : Int) * (16632054322669824153241 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (276625230992239983090232593111469022650804081 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G006082P02AtanP1 * (q11EdgeS003G006082P02AtanDown ^ 2)) = N3.frac (276625230992239983090232593111469022650804081) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (276625230992239983090232593111469022650804081 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (276625230992239983090232593111469022650804081 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G006082P02AtanP1 * (q11EdgeS003G006082P02AtanDown ^ 2)) = q11EdgeS003G006082P02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G006082P02AtanDown ^ 2) 1 q11EdgeS003G006082P02AtanP1 q11EdgeS003G006082P02AtanP2 q11EdgeS003G006082P02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_93b0bd931fecd29d : q11EdgeS003G006082P02AtanP3 = N3.frac (4600845868884023620331583093160154991127051339793964774783612176521) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G006082P02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G006082P02AtanP3_exact : (q11EdgeS003G006082P02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G006082P02AtanP3 := by
  have hBridge1 : q11EdgeS003G006082P02AtanP3 = N3.frac (4600845868884023620331583093160154991127051339793964774783612176521) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_93b0bd931fecd29d
  have hBridge2 : q11EdgeS003G006082P02AtanP2 = N3.frac (276625230992239983090232593111469022650804081) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_a69ebce077d21625
  have hBridge3 : q11EdgeS003G006082P02AtanDown = N3.frac (128965322171) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (128965322171 : Int) * (128965322171 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16632054322669824153241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G006082P02AtanDown * q11EdgeS003G006082P02AtanDown) = N3.frac (16632054322669824153241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G006082P02AtanDown ^ 2) = (q11EdgeS003G006082P02AtanDown * q11EdgeS003G006082P02AtanDown) := pow_two q11EdgeS003G006082P02AtanDown
  have hBridge10 : (q11EdgeS003G006082P02AtanDown ^ 2) = N3.frac (16632054322669824153241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (276625230992239983090232593111469022650804081 : Int) * (16632054322669824153241 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (4600845868884023620331583093160154991127051339793964774783612176521 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G006082P02AtanP2 * (q11EdgeS003G006082P02AtanDown ^ 2)) = N3.frac (4600845868884023620331583093160154991127051339793964774783612176521) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4600845868884023620331583093160154991127051339793964774783612176521 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (4600845868884023620331583093160154991127051339793964774783612176521 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G006082P02AtanP2 * (q11EdgeS003G006082P02AtanDown ^ 2)) = q11EdgeS003G006082P02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G006082P02AtanDown ^ 2) 2 q11EdgeS003G006082P02AtanP2 q11EdgeS003G006082P02AtanP3 q11EdgeS003G006082P02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_6a5d501530775d6e : q11EdgeS003G006082P02AtanP4 = N3.frac (76521518421510128059603587688818130375389578322868099453882160537949539268903515846254561) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G006082P02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G006082P02AtanP4_exact : (q11EdgeS003G006082P02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G006082P02AtanP4 := by
  have hBridge1 : q11EdgeS003G006082P02AtanP4 = N3.frac (76521518421510128059603587688818130375389578322868099453882160537949539268903515846254561) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_6a5d501530775d6e
  have hBridge2 : q11EdgeS003G006082P02AtanP3 = N3.frac (4600845868884023620331583093160154991127051339793964774783612176521) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_93b0bd931fecd29d
  have hBridge3 : q11EdgeS003G006082P02AtanDown = N3.frac (128965322171) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (128965322171 : Int) * (128965322171 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16632054322669824153241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G006082P02AtanDown * q11EdgeS003G006082P02AtanDown) = N3.frac (16632054322669824153241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G006082P02AtanDown ^ 2) = (q11EdgeS003G006082P02AtanDown * q11EdgeS003G006082P02AtanDown) := pow_two q11EdgeS003G006082P02AtanDown
  have hBridge10 : (q11EdgeS003G006082P02AtanDown ^ 2) = N3.frac (16632054322669824153241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4600845868884023620331583093160154991127051339793964774783612176521 : Int) * (16632054322669824153241 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (76521518421510128059603587688818130375389578322868099453882160537949539268903515846254561 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G006082P02AtanP3 * (q11EdgeS003G006082P02AtanDown ^ 2)) = N3.frac (76521518421510128059603587688818130375389578322868099453882160537949539268903515846254561) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (76521518421510128059603587688818130375389578322868099453882160537949539268903515846254561 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (76521518421510128059603587688818130375389578322868099453882160537949539268903515846254561 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G006082P02AtanP3 * (q11EdgeS003G006082P02AtanDown ^ 2)) = q11EdgeS003G006082P02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G006082P02AtanDown ^ 2) 3 q11EdgeS003G006082P02AtanP3 q11EdgeS003G006082P02AtanP4 q11EdgeS003G006082P02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_06530f1293c11249 : q11EdgeS003G006082P02AtanP5 = N3.frac (1272710051239736104441906928674543023883746014961359950723477801477129072327803116118873034496507928863159182201) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G006082P02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G006082P02AtanP5_exact : (q11EdgeS003G006082P02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G006082P02AtanP5 := by
  have hBridge1 : q11EdgeS003G006082P02AtanP5 = N3.frac (1272710051239736104441906928674543023883746014961359950723477801477129072327803116118873034496507928863159182201) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_06530f1293c11249
  have hBridge2 : q11EdgeS003G006082P02AtanP4 = N3.frac (76521518421510128059603587688818130375389578322868099453882160537949539268903515846254561) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_6a5d501530775d6e
  have hBridge3 : q11EdgeS003G006082P02AtanDown = N3.frac (128965322171) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (128965322171 : Int) * (128965322171 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16632054322669824153241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G006082P02AtanDown * q11EdgeS003G006082P02AtanDown) = N3.frac (16632054322669824153241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G006082P02AtanDown ^ 2) = (q11EdgeS003G006082P02AtanDown * q11EdgeS003G006082P02AtanDown) := pow_two q11EdgeS003G006082P02AtanDown
  have hBridge10 : (q11EdgeS003G006082P02AtanDown ^ 2) = N3.frac (16632054322669824153241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (76521518421510128059603587688818130375389578322868099453882160537949539268903515846254561 : Int) * (16632054322669824153241 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (1272710051239736104441906928674543023883746014961359950723477801477129072327803116118873034496507928863159182201 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G006082P02AtanP4 * (q11EdgeS003G006082P02AtanDown ^ 2)) = N3.frac (1272710051239736104441906928674543023883746014961359950723477801477129072327803116118873034496507928863159182201) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1272710051239736104441906928674543023883746014961359950723477801477129072327803116118873034496507928863159182201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (1272710051239736104441906928674543023883746014961359950723477801477129072327803116118873034496507928863159182201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G006082P02AtanP4 * (q11EdgeS003G006082P02AtanDown ^ 2)) = q11EdgeS003G006082P02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G006082P02AtanDown ^ 2) 4 q11EdgeS003G006082P02AtanP4 q11EdgeS003G006082P02AtanP5 q11EdgeS003G006082P02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_c714c49bc2b3071a : q11EdgeS003G006082P02AtanP6 = N3.frac (21167782709227186266415427489433275279135363897133917245122727041255905575274566698109604686202985120786586829122335785699978863663441) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G006082P02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G006082P02AtanP6_exact : (q11EdgeS003G006082P02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G006082P02AtanP6 := by
  have hBridge1 : q11EdgeS003G006082P02AtanP6 = N3.frac (21167782709227186266415427489433275279135363897133917245122727041255905575274566698109604686202985120786586829122335785699978863663441) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_c714c49bc2b3071a
  have hBridge2 : q11EdgeS003G006082P02AtanP5 = N3.frac (1272710051239736104441906928674543023883746014961359950723477801477129072327803116118873034496507928863159182201) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_06530f1293c11249
  have hBridge3 : q11EdgeS003G006082P02AtanDown = N3.frac (128965322171) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (128965322171 : Int) * (128965322171 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16632054322669824153241 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G006082P02AtanDown * q11EdgeS003G006082P02AtanDown) = N3.frac (16632054322669824153241) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G006082P02AtanDown ^ 2) = (q11EdgeS003G006082P02AtanDown * q11EdgeS003G006082P02AtanDown) := pow_two q11EdgeS003G006082P02AtanDown
  have hBridge10 : (q11EdgeS003G006082P02AtanDown ^ 2) = N3.frac (16632054322669824153241) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1272710051239736104441906928674543023883746014961359950723477801477129072327803116118873034496507928863159182201 : Int) * (16632054322669824153241 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (21167782709227186266415427489433275279135363897133917245122727041255905575274566698109604686202985120786586829122335785699978863663441 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G006082P02AtanP5 * (q11EdgeS003G006082P02AtanDown ^ 2)) = N3.frac (21167782709227186266415427489433275279135363897133917245122727041255905575274566698109604686202985120786586829122335785699978863663441) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (21167782709227186266415427489433275279135363897133917245122727041255905575274566698109604686202985120786586829122335785699978863663441 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (21167782709227186266415427489433275279135363897133917245122727041255905575274566698109604686202985120786586829122335785699978863663441 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G006082P02AtanP5 * (q11EdgeS003G006082P02AtanDown ^ 2)) = q11EdgeS003G006082P02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G006082P02AtanDown ^ 2) 5 q11EdgeS003G006082P02AtanP5 q11EdgeS003G006082P02AtanP6 q11EdgeS003G006082P02AtanP5_exact hBridge19
def q11EdgeS003G006082P02AtanSeries : QI := ⟨((2578930026728979992202825245886446771409514045448586736959346102868767749447944596533502722415002180468101888597201721584990500718811102715121671532526382239707 : Rat) / (6435 * 2 ^ 520)), ((2578930026751771054941682451113754640904297528150214573945115257988184444701730428529069837370620441777690822573071327790916447423320402225629135340813015429157 : Rat) / (6435 * 2 ^ 520))⟩
def q11EdgeS003G006082P02AtanShifted : QI := ⟨((2578930026728979992202825245886446771409514045448586736959346102868767749447944596533502722415002180468101888597201721584990500718811102715121671532526382239707 : Rat) / (6435 * 2 ^ 520)), ((2578930026751771054941682451113754640904297528150214573945115257988184444701730428529069837370620441777690822573071327790916447423320402225629135340813015429157 : Rat) / (6435 * 2 ^ 520))⟩
def q11EdgeS003G006082P02AtanPositive : QI := ⟨((612564327063858966565381672345650803804131335465467551656509360187566950492182225366738801794213506704823904410672184450167492366070877078346766064989336091989488416210031151 : Rat) / (122737884521484375 * 2 ^ 520)), ((612564327064293671591041131222921675029193797543692682698390753534553189372862677005822941444911749904136316905236446007920544145131617507541782235304736686639466761702075857 : Rat) / (122737884521484375 * 2 ^ 520))⟩
def q11EdgeS003G006082P02AtanValue : QI := ⟨((1598730092125 : Rat) / 1099511627776), ((1598730092127 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_31a02f64a7294c40 : q11EdgeS003G006082P02AtanSeries.lo = N3.frac (2578930026728979992202825245886446771409514045448586736959346102868767749447944596533502722415002180468101888597201721584990500718811102715121671532526382239707) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G006082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3c5e01772dc125a5 : q11EdgeS003G006082P02AtanSeries.hi = N3.frac (2578930026751771054941682451113754640904297528150214573945115257988184444701730428529069837370620441777690822573071327790916447423320402225629135340813015429157) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G006082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G006082P02AtanSeries_exact : atser q11EdgeS003G006082P02AtanRatio = q11EdgeS003G006082P02AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G006082P02AtanRatio q11EdgeS003G006082P02AtanDown q11EdgeS003G006082P02AtanUp q11EdgeS003G006082P02AtanH0 q11EdgeS003G006082P02AtanP6 q11EdgeS003G006082P02AtanSeries
    q11EdgeS003G006082P02AtanDown_exact q11EdgeS003G006082P02AtanUp_exact q11EdgeS003G006082P02AtanH0_exact q11EdgeS003G006082P02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G006082P02AtanDown = N3.frac (128965322171) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G006082P02AtanUp = N3.frac (32241330543) (274877906944) := rfl
  have hBridge6 : q11EdgeS003G006082P02AtanH0 = N3.frac (1272399840235672413619222430607770955178699870726267919216152973342255982575478090086035235140539966198872883654580249658299) (((495 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_3e825553dcd2671e
  have hBridge7 : q11EdgeS003G006082P02AtanP6 = N3.frac (21167782709227186266415427489433275279135363897133917245122727041255905575274566698109604686202985120786586829122335785699978863663441) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_c714c49bc2b3071a
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (128965322171 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 128965322171 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G006082P02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt14 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt15 : (128965322171 : Int) * (1272399840235672413619222430607770955178699870726267919216152973342255982575478090086035235140539966198872883654580249658299 : Int) * (((495 * 2 ^ 440 : Nat) : Int) : Int) = (164095455326322421389220188881840872570797429705129193954172969994303617440798694212297295207957477203739091697588741776956143198847129 : Int) * 1099511627776 * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G006082P02AtanDown * q11EdgeS003G006082P02AtanH0) = N3.frac (164095455326322421389220188881840872570797429705129193954172969994303617440798694212297295207957477203739091697588741776956143198847129) (((495 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (128965322171 : Int) * (21167782709227186266415427489433275279135363897133917245122727041255905575274566698109604686202985120786586829122335785699978863663441 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (2729909916741207291280092243499452044581422159313197741048505271309661470971639586004132865025619334804161519353227359774840188900246153879450411 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G006082P02AtanDown * q11EdgeS003G006082P02AtanP6) = N3.frac (2729909916741207291280092243499452044581422159313197741048505271309661470971639586004132865025619334804161519353227359774840188900246153879450411) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (2729909916741207291280092243499452044581422159313197741048505271309661470971639586004132865025619334804161519353227359774840188900246153879450411 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (2729909916741207291280092243499452044581422159313197741048505271309661470971639586004132865025619334804161519353227359774840188900246153879450411 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G006082P02AtanDown * q11EdgeS003G006082P02AtanP6) / (13 : Rat)) = N3.frac (2729909916741207291280092243499452044581422159313197741048505271309661470971639586004132865025619334804161519353227359774840188900246153879450411) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : ((164095455326322421389220188881840872570797429705129193954172969994303617440798694212297295207957477203739091697588741776956143198847129 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (2729909916741207291280092243499452044581422159313197741048505271309661470971639586004132865025619334804161519353227359774840188900246153879450411 : Int) * ((495 * 2 ^ 440 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (2578930026728979992202825245886446771409514045448586736959346102868767749447944596533502722415002180468101888597201721584990500718811102715121671532526382239707 : Int) * ((495 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G006082P02AtanDown * q11EdgeS003G006082P02AtanH0) - ((q11EdgeS003G006082P02AtanDown * q11EdgeS003G006082P02AtanP6) / (13 : Rat))) = N3.frac (2578930026728979992202825245886446771409514045448586736959346102868767749447944596533502722415002180468101888597201721584990500718811102715121671532526382239707) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt37 : ((164095455326322421389220188881840872570797429705129193954172969994303617440798694212297295207957477203739091697588741776956143198847129 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (2729909916741207291280092243499452044581422159313197741048505271309661470971639586004132865025619334804161519353227359774840188900246153879450411 : Int) * ((495 * 2 ^ 440 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (2578930026731682603020399041104814062730578502972722344897066168632405769666541161389764645605146272004477251738657841489150195804988194502132915224867038146597 : Int) * ((495 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G006082P02AtanDown * q11EdgeS003G006082P02AtanH0) + ((q11EdgeS003G006082P02AtanDown * q11EdgeS003G006082P02AtanP6) / (13 : Rat))) = N3.frac (2578930026731682603020399041104814062730578502972722344897066168632405769666541161389764645605146272004477251738657841489150195804988194502132915224867038146597) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((32241330543 : Int) * 1099511627776 - (128965322171 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS003G006082P02AtanUp - q11EdgeS003G006082P02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt47 : ((2578930026731682603020399041104814062730578502972722344897066168632405769666541161389764645605146272004477251738657841489150195804988194502132915224867038146597 : Int) * 1099511627776 + (1 : Int) * ((6435 * 2 ^ 520 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (2578930026751771054941682451113754640904297528150214573945115257988184444701730428529069837370620441777690822573071327790916447423320402225629135340813015429157 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G006082P02AtanDown * q11EdgeS003G006082P02AtanH0) + ((q11EdgeS003G006082P02AtanDown * q11EdgeS003G006082P02AtanP6) / (13 : Rat))) + (q11EdgeS003G006082P02AtanUp - q11EdgeS003G006082P02AtanDown)) = N3.frac (2578930026751771054941682451113754640904297528150214573945115257988184444701730428529069837370620441777690822573071327790916447423320402225629135340813015429157) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G006082P02AtanSeries.lo = N3.frac (2578930026728979992202825245886446771409514045448586736959346102868767749447944596533502722415002180468101888597201721584990500718811102715121671532526382239707) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_31a02f64a7294c40
  have hBridge52 : q11EdgeS003G006082P02AtanSeries.hi = N3.frac (2578930026751771054941682451113754640904297528150214573945115257988184444701730428529069837370620441777690822573071327790916447423320402225629135340813015429157) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3c5e01772dc125a5
  have hInt53 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt54 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt55 : (2578930026728979992202825245886446771409514045448586736959346102868767749447944596533502722415002180468101888597201721584990500718811102715121671532526382239707 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (2578930026728979992202825245886446771409514045448586736959346102868767749447944596533502722415002180468101888597201721584990500718811102715121671532526382239707 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G006082P02AtanDown * q11EdgeS003G006082P02AtanH0) - ((q11EdgeS003G006082P02AtanDown * q11EdgeS003G006082P02AtanP6) / (13 : Rat))) = q11EdgeS003G006082P02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt58 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt59 : (2578930026751771054941682451113754640904297528150214573945115257988184444701730428529069837370620441777690822573071327790916447423320402225629135340813015429157 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (2578930026751771054941682451113754640904297528150214573945115257988184444701730428529069837370620441777690822573071327790916447423320402225629135340813015429157 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G006082P02AtanDown * q11EdgeS003G006082P02AtanH0) + ((q11EdgeS003G006082P02AtanDown * q11EdgeS003G006082P02AtanP6) / (13 : Rat))) + (q11EdgeS003G006082P02AtanUp - q11EdgeS003G006082P02AtanDown)) = q11EdgeS003G006082P02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_a2d634cd9f7cf18b : q11EdgeS003G006082P02AtanShifted.lo = N3.frac (2578930026728979992202825245886446771409514045448586736959346102868767749447944596533502722415002180468101888597201721584990500718811102715121671532526382239707) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G006082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_17d66598a691d011 : q11EdgeS003G006082P02AtanShifted.hi = N3.frac (2578930026751771054941682451113754640904297528150214573945115257988184444701730428529069837370620441777690822573071327790916447423320402225629135340813015429157) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G006082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G006082P02AtanShifted_exact : atanS q11EdgeS003G006082P02AtanReduced = q11EdgeS003G006082P02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G006082P02AtanReduced q11EdgeS003G006082P02AtanRatio q11EdgeS003G006082P02AtanIndex q11EdgeS003G006082P02AtanSeries q11EdgeS003G006082P02AtanShifted
    q11EdgeS003G006082P02AtanIndex_exact q11EdgeS003G006082P02AtanRatio_exact q11EdgeS003G006082P02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G006082P02AtanSeries.lo = N3.frac (2578930026728979992202825245886446771409514045448586736959346102868767749447944596533502722415002180468101888597201721584990500718811102715121671532526382239707) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_31a02f64a7294c40
  have hBridge5 : q11EdgeS003G006082P02AtanSeries.hi = N3.frac (2578930026751771054941682451113754640904297528150214573945115257988184444701730428529069837370620441777690822573071327790916447423320402225629135340813015429157) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3c5e01772dc125a5
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt8 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt9 : ((0 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) + (2578930026728979992202825245886446771409514045448586736959346102868767749447944596533502722415002180468101888597201721584990500718811102715121671532526382239707 : Int) * 1) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (2578930026728979992202825245886446771409514045448586736959346102868767749447944596533502722415002180468101888597201721584990500718811102715121671532526382239707 : Int) * 1 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS003G006082P02AtanSeries.lo) = N3.frac (2578930026728979992202825245886446771409514045448586736959346102868767749447944596533502722415002180468101888597201721584990500718811102715121671532526382239707) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt13 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt14 : ((0 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) + (2578930026751771054941682451113754640904297528150214573945115257988184444701730428529069837370620441777690822573071327790916447423320402225629135340813015429157 : Int) * 1) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (2578930026751771054941682451113754640904297528150214573945115257988184444701730428529069837370620441777690822573071327790916447423320402225629135340813015429157 : Int) * 1 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS003G006082P02AtanSeries.hi) = N3.frac (2578930026751771054941682451113754640904297528150214573945115257988184444701730428529069837370620441777690822573071327790916447423320402225629135340813015429157) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS003G006082P02AtanShifted.lo = N3.frac (2578930026728979992202825245886446771409514045448586736959346102868767749447944596533502722415002180468101888597201721584990500718811102715121671532526382239707) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a2d634cd9f7cf18b
  have hBridge17 : q11EdgeS003G006082P02AtanShifted.hi = N3.frac (2578930026751771054941682451113754640904297528150214573945115257988184444701730428529069837370620441777690822573071327790916447423320402225629135340813015429157) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_17d66598a691d011
  have hInt18 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt19 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt20 : (2578930026728979992202825245886446771409514045448586736959346102868767749447944596533502722415002180468101888597201721584990500718811102715121671532526382239707 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (2578930026728979992202825245886446771409514045448586736959346102868767749447944596533502722415002180468101888597201721584990500718811102715121671532526382239707 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS003G006082P02AtanSeries.lo) = q11EdgeS003G006082P02AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt23 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt24 : (2578930026751771054941682451113754640904297528150214573945115257988184444701730428529069837370620441777690822573071327790916447423320402225629135340813015429157 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (2578930026751771054941682451113754640904297528150214573945115257988184444701730428529069837370620441777690822573071327790916447423320402225629135340813015429157 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS003G006082P02AtanSeries.hi) = q11EdgeS003G006082P02AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS003G006082P02AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_dac44c197f6b33e2 : q11EdgeS003G006082P02AtanPositive.lo = N3.frac (612564327063858966565381672345650803804131335465467551656509360187566950492182225366738801794213506704823904410672184450167492366070877078346766064989336091989488416210031151) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G006082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d2f9b19a1b594941 : q11EdgeS003G006082P02AtanPositive.hi = N3.frac (612564327064293671591041131222921675029193797543692682698390753534553189372862677005822941444911749904136316905236446007920544145131617507541782235304736686639466761702075857) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G006082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G006082P02AtanPositive_exact : atanP q11EdgeS003G006082P02AtanMagnitude = q11EdgeS003G006082P02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G006082P02AtanMagnitude q11EdgeS003G006082P02AtanReduced q11EdgeS003G006082P02AtanShifted q11EdgeS003G006082P02AtanPositive
    q11EdgeS003G006082P02AtanReduced_exact q11EdgeS003G006082P02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G006082P02AtanMagnitude = N3.frac (9501202928191262204429) (1114427229050000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1114427229050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1114427229049999999999 rfl
  have hInt7 : (1 : Int) * 1114427229050000000000 < (9501202928191262204429 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8386775699141262204428 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G006082P02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G006082P02AtanShifted.lo = N3.frac (2578930026728979992202825245886446771409514045448586736959346102868767749447944596533502722415002180468101888597201721584990500718811102715121671532526382239707) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a2d634cd9f7cf18b
  have hBridge24 : q11EdgeS003G006082P02AtanShifted.hi = N3.frac (2578930026751771054941682451113754640904297528150214573945115257988184444701730428529069837370620441777690822573071327790916447423320402225629135340813015429157) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_17d66598a691d011
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt33 : ((157079632679489661923 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) - (2578930026751771054941682451113754640904297528150214573945115257988184444701730428529069837370620441777690822573071327790916447423320402225629135340813015429157 : Int) * 100000000000000000000) * (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) = (612564327063858966565381672345650803804131335465467551656509360187566950492182225366738801794213506704823904410672184450167492366070877078346766064989336091989488416210031151 : Int) * 100000000000000000000 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G006082P02AtanShifted.hi) = N3.frac (612564327063858966565381672345650803804131335465467551656509360187566950492182225366738801794213506704823904410672184450167492366070877078346766064989336091989488416210031151) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt42 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt43 : ((314159265358979323847 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) - (2578930026728979992202825245886446771409514045448586736959346102868767749447944596533502722415002180468101888597201721584990500718811102715121671532526382239707 : Int) * 200000000000000000000) * (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) = (612564327064293671591041131222921675029193797543692682698390753534553189372862677005822941444911749904136316905236446007920544145131617507541782235304736686639466761702075857 : Int) * 200000000000000000000 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G006082P02AtanShifted.lo) = N3.frac (612564327064293671591041131222921675029193797543692682698390753534553189372862677005822941444911749904136316905236446007920544145131617507541782235304736686639466761702075857) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G006082P02AtanPositive.lo = N3.frac (612564327063858966565381672345650803804131335465467551656509360187566950492182225366738801794213506704823904410672184450167492366070877078346766064989336091989488416210031151) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_dac44c197f6b33e2
  have hBridge46 : q11EdgeS003G006082P02AtanPositive.hi = N3.frac (612564327064293671591041131222921675029193797543692682698390753534553189372862677005822941444911749904136316905236446007920544145131617507541782235304736686639466761702075857) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d2f9b19a1b594941
  have hInt47 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt48 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt49 : (612564327063858966565381672345650803804131335465467551656509360187566950492182225366738801794213506704823904410672184450167492366070877078346766064989336091989488416210031151 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) = (612564327063858966565381672345650803804131335465467551656509360187566950492182225366738801794213506704823904410672184450167492366070877078346766064989336091989488416210031151 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G006082P02AtanShifted.hi) = q11EdgeS003G006082P02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt52 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt53 : (612564327064293671591041131222921675029193797543692682698390753534553189372862677005822941444911749904136316905236446007920544145131617507541782235304736686639466761702075857 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) = (612564327064293671591041131222921675029193797543692682698390753534553189372862677005822941444911749904136316905236446007920544145131617507541782235304736686639466761702075857 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G006082P02AtanShifted.lo) = q11EdgeS003G006082P02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G006082P02AtanValue_exact : atanI q11EdgeS003G006082P02AtanArgument = q11EdgeS003G006082P02AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G006082P02AtanArgument q11EdgeS003G006082P02AtanMagnitude q11EdgeS003G006082P02AtanPositive q11EdgeS003G006082P02AtanValue
    q11EdgeS003G006082P02AtanMagnitude_exact q11EdgeS003G006082P02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G006082P02AtanArgument = N3.frac (9501202928191262204429) (1114427229050000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1114427229050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1114427229049999999999 rfl
  have hInt7 : (0 : Int) * 1114427229050000000000 ≤ (9501202928191262204429 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9501202928191262204429 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G006082P02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G006082P02AtanPositive.lo = N3.frac (612564327063858966565381672345650803804131335465467551656509360187566950492182225366738801794213506704823904410672184450167492366070877078346766064989336091989488416210031151) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_dac44c197f6b33e2
  have hBridge10 : q11EdgeS003G006082P02AtanPositive.hi = N3.frac (612564327064293671591041131222921675029193797543692682698390753534553189372862677005822941444911749904136316905236446007920544145131617507541782235304736686639466761702075857) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d2f9b19a1b594941
  have hInt11 : 0 < ((122737884521484375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt12 : (1598730092125 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) ≤ (612564327063858966565381672345650803804131335465467551656509360187566950492182225366738801794213506704823904410672184450167492366070877078346766064989336091989488416210031151 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 75280509784345925492680668923982268707026921112729619704535340168490885586395189390106016849024914577210980093355750798304993285483763027032371567232082788587535535676850176 rfl
  have hInt13 : (612564327063858966565381672345650803804131335465467551656509360187566950492182225366738801794213506704823904410672184450167492366070877078346766064989336091989488416210031151 : Int) * 1099511627776 < ((1598730092125 : Int)+1) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 346004861451887533178016845057729742183254910213012818701964258905481534010886425823370844033318950448108136153861230340581267631971687058931009933520608411412464464323149823 rfl
  have hBridge14 : (rdn q11EdgeS003G006082P02AtanPositive.lo) = N3.frac (1598730092125) 1099511627776 := root129_rdn_cert (1598730092125 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((122737884521484375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt16 : ((1598730092127 : Int)-1) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) < (612564327064293671591041131222921675029193797543692682698390753534553189372862677005822941444911749904136316905236446007920544145131617507541782235304736686639466761702075857 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 131958368913351944821412184080377184720330766636904809769812036663462086181363223340358591026193715411803841046618164286106154048053415711196749211595439203696921888300204031 rfl
  have hInt17 : (612564327064293671591041131222921675029193797543692682698390753534553189372862677005822941444911749904136316905236446007920544145131617507541782235304736686639466761702075857 : Int) * 1099511627776 ≤ (1598730092127 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 289327002322881513849285329901334826169951064688837628636687562410510333415918391873118269856150149613515275200598816852780106869402034374766632289157251996303078111699795968 rfl
  have hBridge18 : (rup q11EdgeS003G006082P02AtanPositive.hi) = N3.frac (1598730092127) 1099511627776 := root129_rup_cert (1598730092127 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G006082P02AtanValue.lo = N3.frac (1598730092125) (1099511627776) := rfl
  have hBridge20 : q11EdgeS003G006082P02AtanValue.hi = N3.frac (1598730092127) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1598730092125 : Int) * 1099511627776 = (1598730092125 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G006082P02AtanPositive.lo) = q11EdgeS003G006082P02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1598730092127 : Int) * 1099511627776 = (1598730092127 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G006082P02AtanPositive.hi) = q11EdgeS003G006082P02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G006082P02 : EV := ⟨⟨((-393388040871 : Rat) / 1099511627776), ((-98347010217 : Rat) / 274877906944)⟩, ⟨((351505044223 : Rat) / 549755813888), ((703010088447 : Rat) / 1099511627776)⟩, ⟨((1598730092125 : Rat) / 1099511627776), ((1598730092127 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS003G006082P02AtU_exact : edge q11EdgeS003G006082P02U q11EdgeS003G006082Y = q11EdgeS003G006082P02 := by
  refine q11Edge082_exact q11EdgeS003G006082P02U q11EdgeS003G006082Y q11EdgeS003G006082P02LogArgument q11EdgeS003G006082P02AtanArgument q11EdgeS003G006082P02LogValue q11EdgeS003G006082P02AtanValue q11EdgeS003G006082P02
    q11EdgeS003G006082P02LogArgument_exact q11EdgeS003G006082P02AtanArgument_exact q11EdgeS003G006082P02LogValue_exact q11EdgeS003G006082P02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G006082P02U = N3.frac (9501202928191262204429) (5047365536463761605000) := rfl
  have hBridge5 : q11EdgeS003G006082Y = N3.frac (222885445810000000) (1009473107292752321) := rfl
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
  have hInt17 : 0 < (5047365536463761605000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5047365536463761604999 rfl
  have hInt18 : (0 : Int) * 5047365536463761605000 ≤ (9501202928191262204429 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9501202928191262204429 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G006082P02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1009473107292752321 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1009473107292752320 rfl
  have hInt22 : (0 : Int) * 1009473107292752321 ≤ (222885445810000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 222885445810000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G006082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G006082P02LogValue.lo = N3.frac (351505044223) (274877906944) := rfl
  have hBridge25 : q11EdgeS003G006082P02LogValue.hi = N3.frac (703010088447) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (351505044223 : Int) * (549755813888 : Int) = (351505044223 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G006082P02LogValue.lo) = N3.frac (351505044223) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (703010088447 : Int) * (1099511627776 : Int) = (703010088447 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G006082P02LogValue.hi) = N3.frac (703010088447) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G006082P02AtanValue.lo = N3.frac (1598730092125) (1099511627776) := rfl
  have hBridge37 : q11EdgeS003G006082P02AtanValue.hi = N3.frac (1598730092127) (1099511627776) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((351505044223 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-198250769665 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G006082P02LogValue.lo) - (1 : Rat)) = N3.frac (-198250769665) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5047365536463761605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (554963709697775400514956034048000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (9501202928191262204429 : Int) * (-198250769665 : Int) * (554963709697775400514956034048000 : Int) = (-376724158651453891671174764369257 : Int) * 5047365536463761605000 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS003G006082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G006082P02LogValue.lo) - (1 : Rat))) = N3.frac (-376724158651453891671174764369257) (554963709697775400514956034048000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1009473107292752321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8671307964027740633046188032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (222885445810000000 : Int) * (1598730092125 : Int) * (8671307964027740633046188032 : Int) = (2783856791508929650361328125 : Int) * 1009473107292752321 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS003G006082Y * q11EdgeS003G006082P02AtanValue.lo) = N3.frac (2783856791508929650361328125) (8671307964027740633046188032) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (554963709697775400514956034048000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8671307964027740633046188032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (554963709697775400514956034048000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-376724158651453891671174764369257 : Int) * 8671307964027740633046188032 + (2783856791508929650361328125 : Int) * 554963709697775400514956034048000) * (554963709697775400514956034048000 : Int) = (-198557323994882394048049764369257 : Int) * 554963709697775400514956034048000 * 8671307964027740633046188032 := rfl
  have hBridge57 : ((q11EdgeS003G006082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G006082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS003G006082Y * q11EdgeS003G006082P02AtanValue.lo)) = N3.frac (-198557323994882394048049764369257) (554963709697775400514956034048000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((703010088447 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-396501539329 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G006082P02LogValue.hi) - (1 : Rat)) = N3.frac (-396501539329) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5047365536463761605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (5549637096977754005149560340480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (9501202928191262204429 : Int) * (-396501539329 : Int) * (5549637096977754005149560340480000 : Int) = (-3767241586505037713783556381488141 : Int) * 5047365536463761605000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS003G006082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G006082P02LogValue.hi) - (1 : Rat))) = N3.frac (-3767241586505037713783556381488141) (5549637096977754005149560340480000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1009473107292752321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8671307964027740633046188032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (222885445810000000 : Int) * (1598730092127 : Int) * (8671307964027740633046188032 : Int) = (2783856791512412235452109375 : Int) * 1009473107292752321 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS003G006082Y * q11EdgeS003G006082P02AtanValue.hi) = N3.frac (2783856791512412235452109375) (8671307964027740633046188032) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (5549637096977754005149560340480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8671307964027740633046188032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (5549637096977754005149560340480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-3767241586505037713783556381488141 : Int) * 8671307964027740633046188032 + (2783856791512412235452109375 : Int) * 5549637096977754005149560340480000) * (5549637096977754005149560340480000 : Int) = (-1985573239937093883094206381488141 : Int) * 5549637096977754005149560340480000 * 8671307964027740633046188032 := rfl
  have hBridge77 : ((q11EdgeS003G006082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G006082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS003G006082Y * q11EdgeS003G006082P02AtanValue.hi)) = N3.frac (-1985573239937093883094206381488141) (5549637096977754005149560340480000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (554963709697775400514956034048000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-393388040871 : Int) * 554963709697775400514956034048000 ≤ (-198557323994882394048049764369257 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 50484142100868388947681574125568 rfl
  have hInt80 : (-198557323994882394048049764369257 : Int) * 1099511627776 < ((-393388040871 : Int)+1) * 554963709697775400514956034048000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 504479567596907011567274459922431 rfl
  have hBridge81 : (rdn ((q11EdgeS003G006082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G006082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS003G006082Y * q11EdgeS003G006082P02AtanValue.lo))) = N3.frac (-393388040871) 1099511627776 := root129_rdn_cert (-393388040871 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (5549637096977754005149560340480000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-393388040868 : Int)-1) * 5549637096977754005149560340480000 < (-1985573239937093883094206381488141 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2302901717760173613215050926915583 rfl
  have hInt84 : (-1985573239937093883094206381488141 : Int) * 1099511627776 ≤ (-393388040868 : Int) * 5549637096977754005149560340480000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3246735379217580391934509413564416 rfl
  have hBridge85 : (rup ((q11EdgeS003G006082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G006082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS003G006082Y * q11EdgeS003G006082P02AtanValue.hi))) = N3.frac (-393388040868) 1099511627776 := root129_rup_cert (-393388040868 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G006082P02.g.lo = N3.frac (-393388040871) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-393388040871 : Int) * 1099511627776 = (-393388040871 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G006082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G006082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS003G006082Y * q11EdgeS003G006082P02AtanValue.lo))) = q11EdgeS003G006082P02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G006082P02.g.hi = N3.frac (-98347010217) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-393388040868 : Int) * 274877906944 = (-98347010217 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G006082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G006082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS003G006082Y * q11EdgeS003G006082P02AtanValue.hi))) = q11EdgeS003G006082P02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G006082P02.l.lo = N3.frac (351505044223) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (351505044223 : Int) * 549755813888 = (351505044223 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G006082P02LogValue.lo) = q11EdgeS003G006082P02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G006082P02.l.hi = N3.frac (703010088447) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (703010088447 : Int) * 1099511627776 = (703010088447 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G006082P02LogValue.hi) = q11EdgeS003G006082P02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G006082P02.a.lo = N3.frac (1598730092125) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1598730092125 : Int) * 1099511627776 = (1598730092125 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS003G006082P02AtanValue.lo = q11EdgeS003G006082P02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G006082P02.a.hi = N3.frac (1598730092127) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1598730092127 : Int) * 1099511627776 = (1598730092127 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS003G006082P02AtanValue.hi = q11EdgeS003G006082P02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G006082P02_exact : edge (q11EdgeS003G006082X - pinnedEdge 2) q11EdgeS003G006082Y = q11EdgeS003G006082P02 := by
  rw [q11EdgeS003G006082P02U_exact]
  exact q11EdgeS003G006082P02AtU_exact

end Li2Lean.P0.Q11Data
end
