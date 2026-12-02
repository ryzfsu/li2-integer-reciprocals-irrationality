/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S000G006.Coordinates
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
def q11EdgeS000G006082F02U : Rat := ((24532292021405097572309 : Rat) / 5000124275004297205000)
def q11EdgeS000G006082F02LogArgument : Rat := ((601836610376246383186631706536068645483591481 : Rat) / 25001242765487248743070321215970812025000000)
def q11EdgeS000G006082F02AtanArgument : Rat := ((24532292021405097572309 : Rat) / 57083734550000000000)
theorem q11EdgeS000G006082F02U_exact : q11EdgeS000G006082X + frequencyEdge 2 = q11EdgeS000G006082F02U := by
  have hBridge1 : q11EdgeS000G006082X = N3.frac (12031981333894354559809) (5000124275004297205000) := rfl
  have hBridge2 : frequencyEdge 2 = N3.frac (5) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5000124275004297205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5000124275004297205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12031981333894354559809 : Int) * 2 + (5 : Int) * 5000124275004297205000) * (5000124275004297205000 : Int) = (24532292021405097572309 : Int) * 5000124275004297205000 * 2 := rfl
  have hBridge7 : (q11EdgeS000G006082X + frequencyEdge 2) = N3.frac (24532292021405097572309) (5000124275004297205000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G006082F02U = N3.frac (24532292021405097572309) (5000124275004297205000) := rfl
  have hInt9 : (5000124275004297205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5000124275004297205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (24532292021405097572309 : Int) * 5000124275004297205000 = (24532292021405097572309 : Int) * 5000124275004297205000 := rfl
  have hBridge12 : (q11EdgeS000G006082X + frequencyEdge 2) = q11EdgeS000G006082F02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G006082F02LogArgument_exact : q11EdgeS000G006082F02U ^ 2 + q11EdgeS000G006082Y ^ 2 = q11EdgeS000G006082F02LogArgument := by
  have hBridge1 : q11EdgeS000G006082F02U = N3.frac (24532292021405097572309) (5000124275004297205000) := rfl
  have hInt2 : (5000124275004297205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5000124275004297205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25001242765487248743070321215970812025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (24532292021405097572309 : Int) * (24532292021405097572309 : Int) * (25001242765487248743070321215970812025000000 : Int) = (601833351823496208322929206536068645483591481 : Int) * 5000124275004297205000 * 5000124275004297205000 := rfl
  have hBridge6 : (q11EdgeS000G006082F02U * q11EdgeS000G006082F02U) = N3.frac (601833351823496208322929206536068645483591481) (25001242765487248743070321215970812025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G006082F02U ^ 2) = (q11EdgeS000G006082F02U * q11EdgeS000G006082F02U) := pow_two q11EdgeS000G006082F02U
  have hBridge8 : (q11EdgeS000G006082F02U ^ 2) = N3.frac (601833351823496208322929206536068645483591481) (25001242765487248743070321215970812025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G006082Y = N3.frac (11416746910000000) (1000024855000859441) := rfl
  have hInt10 : (1000024855000859441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1000024855000859441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1000049710619489949722812848638832481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11416746910000000 : Int) * (11416746910000000 : Int) * (1000049710619489949722812848638832481 : Int) = (130342110006994548100000000000000 : Int) * 1000024855000859441 * 1000024855000859441 := rfl
  have hBridge14 : (q11EdgeS000G006082Y * q11EdgeS000G006082Y) = N3.frac (130342110006994548100000000000000) (1000049710619489949722812848638832481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G006082Y ^ 2) = (q11EdgeS000G006082Y * q11EdgeS000G006082Y) := pow_two q11EdgeS000G006082Y
  have hBridge16 : (q11EdgeS000G006082Y ^ 2) = N3.frac (130342110006994548100000000000000) (1000049710619489949722812848638832481) := hBridge15.trans hBridge14
  have hInt17 : (25001242765487248743070321215970812025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1000049710619489949722812848638832481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25001242765487248743070321215970812025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((601833351823496208322929206536068645483591481 : Int) * 1000049710619489949722812848638832481 + (130342110006994548100000000000000 : Int) * 25001242765487248743070321215970812025000000) * (25001242765487248743070321215970812025000000 : Int) = (601836610376246383186631706536068645483591481 : Int) * 25001242765487248743070321215970812025000000 * 1000049710619489949722812848638832481 := rfl
  have hBridge21 : ((q11EdgeS000G006082F02U ^ 2) + (q11EdgeS000G006082Y ^ 2)) = N3.frac (601836610376246383186631706536068645483591481) (25001242765487248743070321215970812025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G006082F02LogArgument = N3.frac (601836610376246383186631706536068645483591481) (25001242765487248743070321215970812025000000) := rfl
  have hInt23 : (25001242765487248743070321215970812025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25001242765487248743070321215970812025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (601836610376246383186631706536068645483591481 : Int) * 25001242765487248743070321215970812025000000 = (601836610376246383186631706536068645483591481 : Int) * 25001242765487248743070321215970812025000000 := rfl
  have hBridge26 : ((q11EdgeS000G006082F02U ^ 2) + (q11EdgeS000G006082Y ^ 2)) = q11EdgeS000G006082F02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G006082F02AtanArgument_exact : q11EdgeS000G006082F02U / q11EdgeS000G006082Y = q11EdgeS000G006082F02AtanArgument := by
  have hBridge1 : q11EdgeS000G006082F02U = N3.frac (24532292021405097572309) (5000124275004297205000) := rfl
  have hBridge2 : q11EdgeS000G006082Y = N3.frac (11416746910000000) (1000024855000859441) := rfl
  have hInt3 : (5000124275004297205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1000024855000859441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (57083734550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (11416746910000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (24532292021405097572309 : Int) * 1000024855000859441 * (57083734550000000000 : Int) = (24532292021405097572309 : Int) * 5000124275004297205000 * (11416746910000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G006082F02U / q11EdgeS000G006082Y) = N3.frac (24532292021405097572309) (57083734550000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G006082F02AtanArgument = N3.frac (24532292021405097572309) (57083734550000000000) := rfl
  have hInt10 : (57083734550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (57083734550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (24532292021405097572309 : Int) * 57083734550000000000 = (24532292021405097572309 : Int) * 57083734550000000000 := rfl
  have hBridge13 : (q11EdgeS000G006082F02U / q11EdgeS000G006082Y) = q11EdgeS000G006082F02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G006082F02LogK : Int := 5
def q11EdgeS000G006082F02LogDown : Rat := ((413558411211 : Rat) / 549755813888)
def q11EdgeS000G006082F02LogUp : Rat := ((827116822423 : Rat) / 1099511627776)
def q11EdgeS000G006082F02LogY : Rat := ((-136197402677 : Rat) / 963314225099)
theorem q11EdgeS000G006082F02LogK_exact : logRed q11EdgeS000G006082F02LogArgument = q11EdgeS000G006082F02LogK := by
  have hBridge1 : q11EdgeS000G006082F02LogArgument = N3.frac (601836610376246383186631706536068645483591481) (25001242765487248743070321215970812025000000) := rfl
  have hInt2 : (25001242765487248743070321215970812025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-10266119318121534071978571297335744260433079 : Int) * 601836610376246383186631706536068645483591481 + (247128773161047008959975817088517079676771895 : Int) * 25001242765487248743070321215970812025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G006082F02LogArgument.num = (601836610376246383186631706536068645483591481 : Int) ∧ q11EdgeS000G006082F02LogArgument.den = (25001242765487248743070321215970812025000000 : Nat) := N3.canonical hInt2 (-10266119318121534071978571297335744260433079) (247128773161047008959975817088517079676771895) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 148 ≤ 601836610376246383186631706536068645483591481 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (601836610376246383186631706536068645483591481 : Nat) < 2 ^ (148 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 601836610376246383186631706536068645483591481 = 148 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25001242765487248743070321215970812025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25001242765487248743070321215970812025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25001242765487248743070321215970812025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt13 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (25001242765487248743070321215970812025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (400019884247795979889125139455532992400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (601836610376246383186631706536068645483591481 : Int) * 1 * (400019884247795979889125139455532992400000000 : Int) = (601836610376246383186631706536068645483591481 : Int) * 25001242765487248743070321215970812025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS000G006082F02LogArgument / pow2z (4 : Int)) = N3.frac (601836610376246383186631706536068645483591481) (400019884247795979889125139455532992400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (400019884247795979889125139455532992400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 400019884247795979889125139455532992399999999 rfl
  have hInt41 : (4 : Int) * 400019884247795979889125139455532992400000000 < (601836610376246383186631706536068645483591481 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 205430294137555230003394561786073966850774442 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS000G006082F02LogArgument / pow2z (4 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (148 : Int) - 144 = 4 := rfl
  have he : (Nat.log2 q11EdgeS000G006082F02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G006082F02LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 601836610376246383186631706536068645483591481 : Int) - (Nat.log2 25001242765487248743070321215970812025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS000G006082F02LogArgument (4) he hBridge42
theorem q11EdgeS000G006082F02LogDown_exact : rdn (q11EdgeS000G006082F02LogArgument / pow2z q11EdgeS000G006082F02LogK) = q11EdgeS000G006082F02LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G006082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS000G006082F02LogK]
  have hBridge8 : pow2z q11EdgeS000G006082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G006082F02LogArgument = N3.frac (601836610376246383186631706536068645483591481) (25001242765487248743070321215970812025000000) := rfl
  have hInt10 : (25001242765487248743070321215970812025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (800039768495591959778250278911065984800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (601836610376246383186631706536068645483591481 : Int) * 1 * (800039768495591959778250278911065984800000000 : Int) = (601836610376246383186631706536068645483591481 : Int) * 25001242765487248743070321215970812025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS000G006082F02LogArgument / pow2z q11EdgeS000G006082F02LogK) = N3.frac (601836610376246383186631706536068645483591481) (800039768495591959778250278911065984800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (800039768495591959778250278911065984800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (827116822422 : Int) * 800039768495591959778250278911065984800000000 ≤ (601836610376246383186631706536068645483591481 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 670427496688063216129439170792988787316576256 rfl
  have hInt18 : (601836610376246383186631706536068645483591481 : Int) * 1099511627776 < ((827116822422 : Int)+1) * 800039768495591959778250278911065984800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 129612271807528743648811108118077197483423743 rfl
  have hBridge19 : (rdn (q11EdgeS000G006082F02LogArgument / pow2z q11EdgeS000G006082F02LogK)) = N3.frac (827116822422) 1099511627776 := root129_rdn_cert (827116822422 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G006082F02LogDown = N3.frac (413558411211) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (827116822422 : Int) * 549755813888 = (413558411211 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G006082F02LogArgument / pow2z q11EdgeS000G006082F02LogK)) = q11EdgeS000G006082F02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G006082F02LogUp_exact : rup (q11EdgeS000G006082F02LogArgument / pow2z q11EdgeS000G006082F02LogK) = q11EdgeS000G006082F02LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G006082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS000G006082F02LogK]
  have hBridge8 : pow2z q11EdgeS000G006082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G006082F02LogArgument = N3.frac (601836610376246383186631706536068645483591481) (25001242765487248743070321215970812025000000) := rfl
  have hInt10 : (25001242765487248743070321215970812025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (800039768495591959778250278911065984800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (601836610376246383186631706536068645483591481 : Int) * 1 * (800039768495591959778250278911065984800000000 : Int) = (601836610376246383186631706536068645483591481 : Int) * 25001242765487248743070321215970812025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS000G006082F02LogArgument / pow2z q11EdgeS000G006082F02LogK) = N3.frac (601836610376246383186631706536068645483591481) (800039768495591959778250278911065984800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (800039768495591959778250278911065984800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((827116822423 : Int)-1) * 800039768495591959778250278911065984800000000 < (601836610376246383186631706536068645483591481 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 670427496688063216129439170792988787316576255 rfl
  have hInt18 : (601836610376246383186631706536068645483591481 : Int) * 1099511627776 ≤ (827116822423 : Int) * 800039768495591959778250278911065984800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 129612271807528743648811108118077197483423744 rfl
  have hBridge19 : (rup (q11EdgeS000G006082F02LogArgument / pow2z q11EdgeS000G006082F02LogK)) = N3.frac (827116822423) 1099511627776 := root129_rup_cert (827116822423 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G006082F02LogUp = N3.frac (827116822423) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (827116822423 : Int) * 1099511627776 = (827116822423 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G006082F02LogArgument / pow2z q11EdgeS000G006082F02LogK)) = q11EdgeS000G006082F02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G006082F02LogY_exact : logCoordinate q11EdgeS000G006082F02LogDown = q11EdgeS000G006082F02LogY := by
  have hBridge1 : q11EdgeS000G006082F02LogDown = N3.frac (413558411211) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((413558411211 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-136197402677 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS000G006082F02LogDown - (1 : Rat)) = N3.frac (-136197402677) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((413558411211 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (963314225099 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS000G006082F02LogDown + (1 : Rat)) = N3.frac (963314225099) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (963314225099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (963314225099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-136197402677 : Int) * 549755813888 * (963314225099 : Int) = (-136197402677 : Int) * 549755813888 * (963314225099 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G006082F02LogDown - (1 : Rat)) / (q11EdgeS000G006082F02LogDown + (1 : Rat))) = N3.frac (-136197402677) (963314225099) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G006082F02LogDown = ((q11EdgeS000G006082F02LogDown - (1 : Rat)) / (q11EdgeS000G006082F02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G006082F02LogDown = N3.frac (-136197402677) (963314225099) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G006082F02LogY = N3.frac (-136197402677) (963314225099) := rfl
  have hInt23 : (963314225099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (963314225099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-136197402677 : Int) * 963314225099 = (-136197402677 : Int) * 963314225099 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G006082F02LogDown = q11EdgeS000G006082F02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G006082F02LogH0 : Rat := ((342928900107468010921489410475822711424276895481904584754965750378404430007745098215800095551452880254479507582131445087764 : Rat) / 340631599459570171345724384188642976870160397198368725324577448376956317751378510558699625948187313829048648913124658505495)
def q11EdgeS000G006082F02LogH1 : Rat := ((123845486634271708217891449199697681362830952432380604350730319548048029737720858117518172755437861 : Rat) / 367070080309091677773655249940314559188849450971642029760285541610211091800740187977936197287204495)
def q11EdgeS000G006082F02LogH2 : Rat := ((80259550817349686336871962741040180136318850201162825569666324867061528224 : Rat) / 395560611733895996415738387720674361842073222804942560506240006429175703495)
def q11EdgeS000G006082F02LogH3 : Rat := ((86599623964845183745983276675960667183638128404415 : Rat) / 596767452125097675199912624550836220216766797603493)
def q11EdgeS000G006082F02LogH4 : Rat := ((10374664851522603238054772 : Rat) / 91869455331530597314420299)
def q11EdgeS000G006082F02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G006082F02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G006082F02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G006082F02LogP1 : Rat := ((18549732495960886766329 : Rat) / 927974296278086841559801)
def q11EdgeS000G006082F02LogP2 : Rat := ((344092575671707309972700349699416202248136241 : Rat) / 861136294552810498123972041198897864670659159601)
def q11EdgeS000G006082F02LogP3 : Rat := ((6382825232556349542284640811891343501662504404582172787681523429289 : Rat) / 799112346937163629122703813577119922913279237989782950517656578644799401)
def q11EdgeS000G006082F02LogP4 : Rat := ((118399700632389621320849996333706544722617578704578408950187374407702036579124958097610081 : Rat) / 741555717796144803583141919071342543815857476710387938909667760828709276365131692884719590479201)
def q11EdgeS000G006082F02LogP5 : Rat := ((2196282774332678513591094517602999543198076848499877943248623575552659144042732495489014155496112269275201762649 : Rat) / 688144645372869033021665422603319145192243226663371162271873633084760237881572748603433587774115785513229593763888199001)
def q11EdgeS000G006082F02LogP6 : Rat := ((40740457949358017616921637413594395224322868737379842097499445554891610192701309104141381047504823998961166335446423301555838583045521 : Rat) / 638580543027421769386511200411954650508342035363802200700170502718858251863636194227433230494597617502477037190555513974265287251985823529958801)
theorem q11EdgeS000G006082F02LogH6_exact : hsum (q11EdgeS000G006082F02LogY ^ 2) 6 0 = q11EdgeS000G006082F02LogH6 := by
  have hBridge1 : q11EdgeS000G006082F02LogY = N3.frac (-136197402677) (963314225099) := rfl
  have hInt2 : (963314225099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (963314225099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (927974296278086841559801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-136197402677 : Int) * (-136197402677 : Int) * (927974296278086841559801 : Int) = (18549732495960886766329 : Int) * 963314225099 * 963314225099 := rfl
  have hBridge6 : (q11EdgeS000G006082F02LogY * q11EdgeS000G006082F02LogY) = N3.frac (18549732495960886766329) (927974296278086841559801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G006082F02LogY ^ 2) = (q11EdgeS000G006082F02LogY * q11EdgeS000G006082F02LogY) := pow_two q11EdgeS000G006082F02LogY
  have hBridge8 : (q11EdgeS000G006082F02LogY ^ 2) = N3.frac (18549732495960886766329) (927974296278086841559801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G006082F02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G006082F02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G006082F02LogH5_exact : hsum (q11EdgeS000G006082F02LogY ^ 2) 5 1 = q11EdgeS000G006082F02LogH5 := by
  have hBridge1 : q11EdgeS000G006082F02LogY = N3.frac (-136197402677) (963314225099) := rfl
  have hInt2 : (963314225099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (963314225099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (927974296278086841559801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-136197402677 : Int) * (-136197402677 : Int) * (927974296278086841559801 : Int) = (18549732495960886766329 : Int) * 963314225099 * 963314225099 := rfl
  have hBridge6 : (q11EdgeS000G006082F02LogY * q11EdgeS000G006082F02LogY) = N3.frac (18549732495960886766329) (927974296278086841559801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G006082F02LogY ^ 2) = (q11EdgeS000G006082F02LogY * q11EdgeS000G006082F02LogY) := pow_two q11EdgeS000G006082F02LogY
  have hBridge8 : (q11EdgeS000G006082F02LogY ^ 2) = N3.frac (18549732495960886766329) (927974296278086841559801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G006082F02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G006082F02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (927974296278086841559801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (18549732495960886766329 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 927974296278086841559801 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G006082F02LogY ^ 2) * q11EdgeS000G006082F02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G006082F02LogY ^ 2) * q11EdgeS000G006082F02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G006082F02LogY ^ 2) * q11EdgeS000G006082F02LogH6)) = q11EdgeS000G006082F02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G006082F02LogY ^ 2) 5 0 q11EdgeS000G006082F02LogH6 q11EdgeS000G006082F02LogH5 q11EdgeS000G006082F02LogH6_exact hBridge32
theorem q11EdgeS000G006082F02LogH4_exact : hsum (q11EdgeS000G006082F02LogY ^ 2) 4 2 = q11EdgeS000G006082F02LogH4 := by
  have hBridge1 : q11EdgeS000G006082F02LogY = N3.frac (-136197402677) (963314225099) := rfl
  have hInt2 : (963314225099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (963314225099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (927974296278086841559801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-136197402677 : Int) * (-136197402677 : Int) * (927974296278086841559801 : Int) = (18549732495960886766329 : Int) * 963314225099 * 963314225099 := rfl
  have hBridge6 : (q11EdgeS000G006082F02LogY * q11EdgeS000G006082F02LogY) = N3.frac (18549732495960886766329) (927974296278086841559801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G006082F02LogY ^ 2) = (q11EdgeS000G006082F02LogY * q11EdgeS000G006082F02LogY) := pow_two q11EdgeS000G006082F02LogY
  have hBridge8 : (q11EdgeS000G006082F02LogY ^ 2) = N3.frac (18549732495960886766329) (927974296278086841559801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G006082F02LogH4 = N3.frac (10374664851522603238054772) (91869455331530597314420299) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G006082F02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (927974296278086841559801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10207717259058955257157811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (18549732495960886766329 : Int) * (1 : Int) * (10207717259058955257157811 : Int) = (18549732495960886766329 : Int) * 927974296278086841559801 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G006082F02LogY ^ 2) * q11EdgeS000G006082F02LogH5) = N3.frac (18549732495960886766329) (10207717259058955257157811) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10207717259058955257157811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (91869455331530597314420299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10207717259058955257157811 + (18549732495960886766329 : Int) * 9) * (91869455331530597314420299 : Int) = (10374664851522603238054772 : Int) * 9 * 10207717259058955257157811 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G006082F02LogY ^ 2) * q11EdgeS000G006082F02LogH5)) = N3.frac (10374664851522603238054772) (91869455331530597314420299) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (91869455331530597314420299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (91869455331530597314420299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10374664851522603238054772 : Int) * 91869455331530597314420299 = (10374664851522603238054772 : Int) * 91869455331530597314420299 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G006082F02LogY ^ 2) * q11EdgeS000G006082F02LogH5)) = q11EdgeS000G006082F02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G006082F02LogY ^ 2) 4 1 q11EdgeS000G006082F02LogH5 q11EdgeS000G006082F02LogH4 q11EdgeS000G006082F02LogH5_exact hBridge32
theorem q11EdgeS000G006082F02LogH3_exact : hsum (q11EdgeS000G006082F02LogY ^ 2) 3 3 = q11EdgeS000G006082F02LogH3 := by
  have hBridge1 : q11EdgeS000G006082F02LogY = N3.frac (-136197402677) (963314225099) := rfl
  have hInt2 : (963314225099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (963314225099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (927974296278086841559801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-136197402677 : Int) * (-136197402677 : Int) * (927974296278086841559801 : Int) = (18549732495960886766329 : Int) * 963314225099 * 963314225099 := rfl
  have hBridge6 : (q11EdgeS000G006082F02LogY * q11EdgeS000G006082F02LogY) = N3.frac (18549732495960886766329) (927974296278086841559801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G006082F02LogY ^ 2) = (q11EdgeS000G006082F02LogY * q11EdgeS000G006082F02LogY) := pow_two q11EdgeS000G006082F02LogY
  have hBridge8 : (q11EdgeS000G006082F02LogY ^ 2) = N3.frac (18549732495960886766329) (927974296278086841559801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G006082F02LogH3 = N3.frac (86599623964845183745983276675960667183638128404415) (596767452125097675199912624550836220216766797603493) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G006082F02LogH4 = N3.frac (10374664851522603238054772) (91869455331530597314420299) := rfl
  have hInt19 : (927974296278086841559801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (91869455331530597314420299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (85252493160728239314273232078690888602395256800499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (18549732495960886766329 : Int) * (10374664851522603238054772 : Int) * (85252493160728239314273232078690888602395256800499 : Int) = (192447257730992061672863513895682654463267371988 : Int) * 927974296278086841559801 * 91869455331530597314420299 := rfl
  have hBridge23 : ((q11EdgeS000G006082F02LogY ^ 2) * q11EdgeS000G006082F02LogH4) = N3.frac (192447257730992061672863513895682654463267371988) (85252493160728239314273232078690888602395256800499) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (85252493160728239314273232078690888602395256800499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (596767452125097675199912624550836220216766797603493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 85252493160728239314273232078690888602395256800499 + (192447257730992061672863513895682654463267371988 : Int) * 7) * (596767452125097675199912624550836220216766797603493 : Int) = (86599623964845183745983276675960667183638128404415 : Int) * 7 * 85252493160728239314273232078690888602395256800499 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G006082F02LogY ^ 2) * q11EdgeS000G006082F02LogH4)) = N3.frac (86599623964845183745983276675960667183638128404415) (596767452125097675199912624550836220216766797603493) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (596767452125097675199912624550836220216766797603493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (596767452125097675199912624550836220216766797603493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (86599623964845183745983276675960667183638128404415 : Int) * 596767452125097675199912624550836220216766797603493 = (86599623964845183745983276675960667183638128404415 : Int) * 596767452125097675199912624550836220216766797603493 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G006082F02LogY ^ 2) * q11EdgeS000G006082F02LogH4)) = q11EdgeS000G006082F02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G006082F02LogY ^ 2) 3 2 q11EdgeS000G006082F02LogH4 q11EdgeS000G006082F02LogH3 q11EdgeS000G006082F02LogH4_exact hBridge32
theorem q11EdgeS000G006082F02LogH2_exact : hsum (q11EdgeS000G006082F02LogY ^ 2) 2 4 = q11EdgeS000G006082F02LogH2 := by
  have hBridge1 : q11EdgeS000G006082F02LogY = N3.frac (-136197402677) (963314225099) := rfl
  have hInt2 : (963314225099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (963314225099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (927974296278086841559801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-136197402677 : Int) * (-136197402677 : Int) * (927974296278086841559801 : Int) = (18549732495960886766329 : Int) * 963314225099 * 963314225099 := rfl
  have hBridge6 : (q11EdgeS000G006082F02LogY * q11EdgeS000G006082F02LogY) = N3.frac (18549732495960886766329) (927974296278086841559801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G006082F02LogY ^ 2) = (q11EdgeS000G006082F02LogY * q11EdgeS000G006082F02LogY) := pow_two q11EdgeS000G006082F02LogY
  have hBridge8 : (q11EdgeS000G006082F02LogY ^ 2) = N3.frac (18549732495960886766329) (927974296278086841559801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G006082F02LogH2 = N3.frac (80259550817349686336871962741040180136318850201162825569666324867061528224) (395560611733895996415738387720674361842073222804942560506240006429175703495) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G006082F02LogH3 = N3.frac (86599623964845183745983276675960667183638128404415) (596767452125097675199912624550836220216766797603493) := rfl
  have hInt19 : (927974296278086841559801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (596767452125097675199912624550836220216766797603493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (79112122346779199283147677544134872368414644560988512101248001285835140699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (18549732495960886766329 : Int) * (86599623964845183745983276675960667183638128404415 : Int) * (79112122346779199283147677544134872368414644560988512101248001285835140699 : Int) = (229485694114097410744857039381061553580841128034862693683664716245277505 : Int) * 927974296278086841559801 * 596767452125097675199912624550836220216766797603493 := rfl
  have hBridge23 : ((q11EdgeS000G006082F02LogY ^ 2) * q11EdgeS000G006082F02LogH3) = N3.frac (229485694114097410744857039381061553580841128034862693683664716245277505) (79112122346779199283147677544134872368414644560988512101248001285835140699) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (79112122346779199283147677544134872368414644560988512101248001285835140699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (395560611733895996415738387720674361842073222804942560506240006429175703495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 79112122346779199283147677544134872368414644560988512101248001285835140699 + (229485694114097410744857039381061553580841128034862693683664716245277505 : Int) * 5) * (395560611733895996415738387720674361842073222804942560506240006429175703495 : Int) = (80259550817349686336871962741040180136318850201162825569666324867061528224 : Int) * 5 * 79112122346779199283147677544134872368414644560988512101248001285835140699 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G006082F02LogY ^ 2) * q11EdgeS000G006082F02LogH3)) = N3.frac (80259550817349686336871962741040180136318850201162825569666324867061528224) (395560611733895996415738387720674361842073222804942560506240006429175703495) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (395560611733895996415738387720674361842073222804942560506240006429175703495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (395560611733895996415738387720674361842073222804942560506240006429175703495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (80259550817349686336871962741040180136318850201162825569666324867061528224 : Int) * 395560611733895996415738387720674361842073222804942560506240006429175703495 = (80259550817349686336871962741040180136318850201162825569666324867061528224 : Int) * 395560611733895996415738387720674361842073222804942560506240006429175703495 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G006082F02LogY ^ 2) * q11EdgeS000G006082F02LogH3)) = q11EdgeS000G006082F02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G006082F02LogY ^ 2) 2 3 q11EdgeS000G006082F02LogH3 q11EdgeS000G006082F02LogH2 q11EdgeS000G006082F02LogH3_exact hBridge32
theorem q11EdgeS000G006082F02LogH1_exact : hsum (q11EdgeS000G006082F02LogY ^ 2) 1 5 = q11EdgeS000G006082F02LogH1 := by
  have hBridge1 : q11EdgeS000G006082F02LogY = N3.frac (-136197402677) (963314225099) := rfl
  have hInt2 : (963314225099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (963314225099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (927974296278086841559801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-136197402677 : Int) * (-136197402677 : Int) * (927974296278086841559801 : Int) = (18549732495960886766329 : Int) * 963314225099 * 963314225099 := rfl
  have hBridge6 : (q11EdgeS000G006082F02LogY * q11EdgeS000G006082F02LogY) = N3.frac (18549732495960886766329) (927974296278086841559801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G006082F02LogY ^ 2) = (q11EdgeS000G006082F02LogY * q11EdgeS000G006082F02LogY) := pow_two q11EdgeS000G006082F02LogY
  have hBridge8 : (q11EdgeS000G006082F02LogY ^ 2) = N3.frac (18549732495960886766329) (927974296278086841559801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G006082F02LogH1 = N3.frac (123845486634271708217891449199697681362830952432380604350730319548048029737720858117518172755437861) (367070080309091677773655249940314559188849450971642029760285541610211091800740187977936197287204495) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G006082F02LogH2 = N3.frac (80259550817349686336871962741040180136318850201162825569666324867061528224) (395560611733895996415738387720674361842073222804942560506240006429175703495) := rfl
  have hInt19 : (927974296278086841559801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (395560611733895996415738387720674361842073222804942560506240006429175703495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (367070080309091677773655249940314559188849450971642029760285541610211091800740187977936197287204495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (18549732495960886766329 : Int) * (80259550817349686336871962741040180136318850201162825569666324867061528224 : Int) * (367070080309091677773655249940314559188849450971642029760285541610211091800740187977936197287204495 : Int) = (1488793197907815626673032552926161633214468775166594430635139011310999137474128791539440326369696 : Int) * 927974296278086841559801 * 395560611733895996415738387720674361842073222804942560506240006429175703495 := rfl
  have hBridge23 : ((q11EdgeS000G006082F02LogY ^ 2) * q11EdgeS000G006082F02LogH2) = N3.frac (1488793197907815626673032552926161633214468775166594430635139011310999137474128791539440326369696) (367070080309091677773655249940314559188849450971642029760285541610211091800740187977936197287204495) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (367070080309091677773655249940314559188849450971642029760285541610211091800740187977936197287204495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (367070080309091677773655249940314559188849450971642029760285541610211091800740187977936197287204495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 367070080309091677773655249940314559188849450971642029760285541610211091800740187977936197287204495 + (1488793197907815626673032552926161633214468775166594430635139011310999137474128791539440326369696 : Int) * 3) * (367070080309091677773655249940314559188849450971642029760285541610211091800740187977936197287204495 : Int) = (123845486634271708217891449199697681362830952432380604350730319548048029737720858117518172755437861 : Int) * 3 * 367070080309091677773655249940314559188849450971642029760285541610211091800740187977936197287204495 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G006082F02LogY ^ 2) * q11EdgeS000G006082F02LogH2)) = N3.frac (123845486634271708217891449199697681362830952432380604350730319548048029737720858117518172755437861) (367070080309091677773655249940314559188849450971642029760285541610211091800740187977936197287204495) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (367070080309091677773655249940314559188849450971642029760285541610211091800740187977936197287204495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (367070080309091677773655249940314559188849450971642029760285541610211091800740187977936197287204495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (123845486634271708217891449199697681362830952432380604350730319548048029737720858117518172755437861 : Int) * 367070080309091677773655249940314559188849450971642029760285541610211091800740187977936197287204495 = (123845486634271708217891449199697681362830952432380604350730319548048029737720858117518172755437861 : Int) * 367070080309091677773655249940314559188849450971642029760285541610211091800740187977936197287204495 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G006082F02LogY ^ 2) * q11EdgeS000G006082F02LogH2)) = q11EdgeS000G006082F02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G006082F02LogY ^ 2) 1 4 q11EdgeS000G006082F02LogH2 q11EdgeS000G006082F02LogH1 q11EdgeS000G006082F02LogH2_exact hBridge32
theorem q11EdgeS000G006082F02LogH0_exact : hsum (q11EdgeS000G006082F02LogY ^ 2) 0 6 = q11EdgeS000G006082F02LogH0 := by
  have hBridge1 : q11EdgeS000G006082F02LogY = N3.frac (-136197402677) (963314225099) := rfl
  have hInt2 : (963314225099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (963314225099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (927974296278086841559801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-136197402677 : Int) * (-136197402677 : Int) * (927974296278086841559801 : Int) = (18549732495960886766329 : Int) * 963314225099 * 963314225099 := rfl
  have hBridge6 : (q11EdgeS000G006082F02LogY * q11EdgeS000G006082F02LogY) = N3.frac (18549732495960886766329) (927974296278086841559801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G006082F02LogY ^ 2) = (q11EdgeS000G006082F02LogY * q11EdgeS000G006082F02LogY) := pow_two q11EdgeS000G006082F02LogY
  have hBridge8 : (q11EdgeS000G006082F02LogY ^ 2) = N3.frac (18549732495960886766329) (927974296278086841559801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G006082F02LogH0 = N3.frac (342928900107468010921489410475822711424276895481904584754965750378404430007745098215800095551452880254479507582131445087764) (340631599459570171345724384188642976870160397198368725324577448376956317751378510558699625948187313829048648913124658505495) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G006082F02LogH1 = N3.frac (123845486634271708217891449199697681362830952432380604350730319548048029737720858117518172755437861) (367070080309091677773655249940314559188849450971642029760285541610211091800740187977936197287204495) := rfl
  have hInt19 : (927974296278086841559801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (367070080309091677773655249940314559188849450971642029760285541610211091800740187977936197287204495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (340631599459570171345724384188642976870160397198368725324577448376956317751378510558699625948187313829048648913124658505495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (18549732495960886766329 : Int) * (123845486634271708217891449199697681362830952432380604350730319548048029737720858117518172755437861 : Int) * (340631599459570171345724384188642976870160397198368725324577448376956317751378510558699625948187313829048648913124658505495 : Int) = (2297300647897839575765026287179734554116498283535859430388302001448112256366587657100469603265566425430858669006786582269 : Int) * 927974296278086841559801 * 367070080309091677773655249940314559188849450971642029760285541610211091800740187977936197287204495 := rfl
  have hBridge23 : ((q11EdgeS000G006082F02LogY ^ 2) * q11EdgeS000G006082F02LogH1) = N3.frac (2297300647897839575765026287179734554116498283535859430388302001448112256366587657100469603265566425430858669006786582269) (340631599459570171345724384188642976870160397198368725324577448376956317751378510558699625948187313829048648913124658505495) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (340631599459570171345724384188642976870160397198368725324577448376956317751378510558699625948187313829048648913124658505495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (340631599459570171345724384188642976870160397198368725324577448376956317751378510558699625948187313829048648913124658505495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 340631599459570171345724384188642976870160397198368725324577448376956317751378510558699625948187313829048648913124658505495 + (2297300647897839575765026287179734554116498283535859430388302001448112256366587657100469603265566425430858669006786582269 : Int) * 1) * (340631599459570171345724384188642976870160397198368725324577448376956317751378510558699625948187313829048648913124658505495 : Int) = (342928900107468010921489410475822711424276895481904584754965750378404430007745098215800095551452880254479507582131445087764 : Int) * 1 * 340631599459570171345724384188642976870160397198368725324577448376956317751378510558699625948187313829048648913124658505495 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G006082F02LogY ^ 2) * q11EdgeS000G006082F02LogH1)) = N3.frac (342928900107468010921489410475822711424276895481904584754965750378404430007745098215800095551452880254479507582131445087764) (340631599459570171345724384188642976870160397198368725324577448376956317751378510558699625948187313829048648913124658505495) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (340631599459570171345724384188642976870160397198368725324577448376956317751378510558699625948187313829048648913124658505495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (340631599459570171345724384188642976870160397198368725324577448376956317751378510558699625948187313829048648913124658505495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (342928900107468010921489410475822711424276895481904584754965750378404430007745098215800095551452880254479507582131445087764 : Int) * 340631599459570171345724384188642976870160397198368725324577448376956317751378510558699625948187313829048648913124658505495 = (342928900107468010921489410475822711424276895481904584754965750378404430007745098215800095551452880254479507582131445087764 : Int) * 340631599459570171345724384188642976870160397198368725324577448376956317751378510558699625948187313829048648913124658505495 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G006082F02LogY ^ 2) * q11EdgeS000G006082F02LogH1)) = q11EdgeS000G006082F02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G006082F02LogY ^ 2) 0 5 q11EdgeS000G006082F02LogH1 q11EdgeS000G006082F02LogH0 q11EdgeS000G006082F02LogH1_exact hBridge32
theorem q11EdgeS000G006082F02LogP0_exact : (q11EdgeS000G006082F02LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G006082F02LogP0 := by
  have hBridge1 : q11EdgeS000G006082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G006082F02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G006082F02LogP1_exact : (q11EdgeS000G006082F02LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G006082F02LogP1 := by
  have hBridge1 : q11EdgeS000G006082F02LogP1 = N3.frac (18549732495960886766329) (927974296278086841559801) := rfl
  have hBridge2 : q11EdgeS000G006082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G006082F02LogY = N3.frac (-136197402677) (963314225099) := rfl
  have hInt4 : (963314225099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (963314225099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (927974296278086841559801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-136197402677 : Int) * (-136197402677 : Int) * (927974296278086841559801 : Int) = (18549732495960886766329 : Int) * 963314225099 * 963314225099 := rfl
  have hBridge8 : (q11EdgeS000G006082F02LogY * q11EdgeS000G006082F02LogY) = N3.frac (18549732495960886766329) (927974296278086841559801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G006082F02LogY ^ 2) = (q11EdgeS000G006082F02LogY * q11EdgeS000G006082F02LogY) := pow_two q11EdgeS000G006082F02LogY
  have hBridge10 : (q11EdgeS000G006082F02LogY ^ 2) = N3.frac (18549732495960886766329) (927974296278086841559801) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (927974296278086841559801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (927974296278086841559801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (18549732495960886766329 : Int) * (927974296278086841559801 : Int) = (18549732495960886766329 : Int) * 1 * 927974296278086841559801 := rfl
  have hBridge15 : (q11EdgeS000G006082F02LogP0 * (q11EdgeS000G006082F02LogY ^ 2)) = N3.frac (18549732495960886766329) (927974296278086841559801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (927974296278086841559801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (927974296278086841559801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (18549732495960886766329 : Int) * 927974296278086841559801 = (18549732495960886766329 : Int) * 927974296278086841559801 := rfl
  have hBridge19 : (q11EdgeS000G006082F02LogP0 * (q11EdgeS000G006082F02LogY ^ 2)) = q11EdgeS000G006082F02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G006082F02LogY ^ 2) 0 q11EdgeS000G006082F02LogP0 q11EdgeS000G006082F02LogP1 q11EdgeS000G006082F02LogP0_exact hBridge19
theorem q11EdgeS000G006082F02LogP2_exact : (q11EdgeS000G006082F02LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G006082F02LogP2 := by
  have hBridge1 : q11EdgeS000G006082F02LogP2 = N3.frac (344092575671707309972700349699416202248136241) (861136294552810498123972041198897864670659159601) := rfl
  have hBridge2 : q11EdgeS000G006082F02LogP1 = N3.frac (18549732495960886766329) (927974296278086841559801) := rfl
  have hBridge3 : q11EdgeS000G006082F02LogY = N3.frac (-136197402677) (963314225099) := rfl
  have hInt4 : (963314225099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (963314225099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (927974296278086841559801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-136197402677 : Int) * (-136197402677 : Int) * (927974296278086841559801 : Int) = (18549732495960886766329 : Int) * 963314225099 * 963314225099 := rfl
  have hBridge8 : (q11EdgeS000G006082F02LogY * q11EdgeS000G006082F02LogY) = N3.frac (18549732495960886766329) (927974296278086841559801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G006082F02LogY ^ 2) = (q11EdgeS000G006082F02LogY * q11EdgeS000G006082F02LogY) := pow_two q11EdgeS000G006082F02LogY
  have hBridge10 : (q11EdgeS000G006082F02LogY ^ 2) = N3.frac (18549732495960886766329) (927974296278086841559801) := hBridge9.trans hBridge8
  have hInt11 : (927974296278086841559801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (927974296278086841559801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (861136294552810498123972041198897864670659159601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (18549732495960886766329 : Int) * (18549732495960886766329 : Int) * (861136294552810498123972041198897864670659159601 : Int) = (344092575671707309972700349699416202248136241 : Int) * 927974296278086841559801 * 927974296278086841559801 := rfl
  have hBridge15 : (q11EdgeS000G006082F02LogP1 * (q11EdgeS000G006082F02LogY ^ 2)) = N3.frac (344092575671707309972700349699416202248136241) (861136294552810498123972041198897864670659159601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (861136294552810498123972041198897864670659159601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (861136294552810498123972041198897864670659159601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (344092575671707309972700349699416202248136241 : Int) * 861136294552810498123972041198897864670659159601 = (344092575671707309972700349699416202248136241 : Int) * 861136294552810498123972041198897864670659159601 := rfl
  have hBridge19 : (q11EdgeS000G006082F02LogP1 * (q11EdgeS000G006082F02LogY ^ 2)) = q11EdgeS000G006082F02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G006082F02LogY ^ 2) 1 q11EdgeS000G006082F02LogP1 q11EdgeS000G006082F02LogP2 q11EdgeS000G006082F02LogP1_exact hBridge19
theorem q11EdgeS000G006082F02LogP3_exact : (q11EdgeS000G006082F02LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G006082F02LogP3 := by
  have hBridge1 : q11EdgeS000G006082F02LogP3 = N3.frac (6382825232556349542284640811891343501662504404582172787681523429289) (799112346937163629122703813577119922913279237989782950517656578644799401) := rfl
  have hBridge2 : q11EdgeS000G006082F02LogP2 = N3.frac (344092575671707309972700349699416202248136241) (861136294552810498123972041198897864670659159601) := rfl
  have hBridge3 : q11EdgeS000G006082F02LogY = N3.frac (-136197402677) (963314225099) := rfl
  have hInt4 : (963314225099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (963314225099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (927974296278086841559801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-136197402677 : Int) * (-136197402677 : Int) * (927974296278086841559801 : Int) = (18549732495960886766329 : Int) * 963314225099 * 963314225099 := rfl
  have hBridge8 : (q11EdgeS000G006082F02LogY * q11EdgeS000G006082F02LogY) = N3.frac (18549732495960886766329) (927974296278086841559801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G006082F02LogY ^ 2) = (q11EdgeS000G006082F02LogY * q11EdgeS000G006082F02LogY) := pow_two q11EdgeS000G006082F02LogY
  have hBridge10 : (q11EdgeS000G006082F02LogY ^ 2) = N3.frac (18549732495960886766329) (927974296278086841559801) := hBridge9.trans hBridge8
  have hInt11 : (861136294552810498123972041198897864670659159601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (927974296278086841559801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (799112346937163629122703813577119922913279237989782950517656578644799401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (344092575671707309972700349699416202248136241 : Int) * (18549732495960886766329 : Int) * (799112346937163629122703813577119922913279237989782950517656578644799401 : Int) = (6382825232556349542284640811891343501662504404582172787681523429289 : Int) * 861136294552810498123972041198897864670659159601 * 927974296278086841559801 := rfl
  have hBridge15 : (q11EdgeS000G006082F02LogP2 * (q11EdgeS000G006082F02LogY ^ 2)) = N3.frac (6382825232556349542284640811891343501662504404582172787681523429289) (799112346937163629122703813577119922913279237989782950517656578644799401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (799112346937163629122703813577119922913279237989782950517656578644799401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (799112346937163629122703813577119922913279237989782950517656578644799401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6382825232556349542284640811891343501662504404582172787681523429289 : Int) * 799112346937163629122703813577119922913279237989782950517656578644799401 = (6382825232556349542284640811891343501662504404582172787681523429289 : Int) * 799112346937163629122703813577119922913279237989782950517656578644799401 := rfl
  have hBridge19 : (q11EdgeS000G006082F02LogP2 * (q11EdgeS000G006082F02LogY ^ 2)) = q11EdgeS000G006082F02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G006082F02LogY ^ 2) 2 q11EdgeS000G006082F02LogP2 q11EdgeS000G006082F02LogP3 q11EdgeS000G006082F02LogP2_exact hBridge19
theorem q11EdgeS000G006082F02LogP4_exact : (q11EdgeS000G006082F02LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G006082F02LogP4 := by
  have hBridge1 : q11EdgeS000G006082F02LogP4 = N3.frac (118399700632389621320849996333706544722617578704578408950187374407702036579124958097610081) (741555717796144803583141919071342543815857476710387938909667760828709276365131692884719590479201) := rfl
  have hBridge2 : q11EdgeS000G006082F02LogP3 = N3.frac (6382825232556349542284640811891343501662504404582172787681523429289) (799112346937163629122703813577119922913279237989782950517656578644799401) := rfl
  have hBridge3 : q11EdgeS000G006082F02LogY = N3.frac (-136197402677) (963314225099) := rfl
  have hInt4 : (963314225099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (963314225099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (927974296278086841559801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-136197402677 : Int) * (-136197402677 : Int) * (927974296278086841559801 : Int) = (18549732495960886766329 : Int) * 963314225099 * 963314225099 := rfl
  have hBridge8 : (q11EdgeS000G006082F02LogY * q11EdgeS000G006082F02LogY) = N3.frac (18549732495960886766329) (927974296278086841559801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G006082F02LogY ^ 2) = (q11EdgeS000G006082F02LogY * q11EdgeS000G006082F02LogY) := pow_two q11EdgeS000G006082F02LogY
  have hBridge10 : (q11EdgeS000G006082F02LogY ^ 2) = N3.frac (18549732495960886766329) (927974296278086841559801) := hBridge9.trans hBridge8
  have hInt11 : (799112346937163629122703813577119922913279237989782950517656578644799401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (927974296278086841559801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (741555717796144803583141919071342543815857476710387938909667760828709276365131692884719590479201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6382825232556349542284640811891343501662504404582172787681523429289 : Int) * (18549732495960886766329 : Int) * (741555717796144803583141919071342543815857476710387938909667760828709276365131692884719590479201 : Int) = (118399700632389621320849996333706544722617578704578408950187374407702036579124958097610081 : Int) * 799112346937163629122703813577119922913279237989782950517656578644799401 * 927974296278086841559801 := rfl
  have hBridge15 : (q11EdgeS000G006082F02LogP3 * (q11EdgeS000G006082F02LogY ^ 2)) = N3.frac (118399700632389621320849996333706544722617578704578408950187374407702036579124958097610081) (741555717796144803583141919071342543815857476710387938909667760828709276365131692884719590479201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (741555717796144803583141919071342543815857476710387938909667760828709276365131692884719590479201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (741555717796144803583141919071342543815857476710387938909667760828709276365131692884719590479201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (118399700632389621320849996333706544722617578704578408950187374407702036579124958097610081 : Int) * 741555717796144803583141919071342543815857476710387938909667760828709276365131692884719590479201 = (118399700632389621320849996333706544722617578704578408950187374407702036579124958097610081 : Int) * 741555717796144803583141919071342543815857476710387938909667760828709276365131692884719590479201 := rfl
  have hBridge19 : (q11EdgeS000G006082F02LogP3 * (q11EdgeS000G006082F02LogY ^ 2)) = q11EdgeS000G006082F02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G006082F02LogY ^ 2) 3 q11EdgeS000G006082F02LogP3 q11EdgeS000G006082F02LogP4 q11EdgeS000G006082F02LogP3_exact hBridge19
theorem q11EdgeS000G006082F02LogP5_exact : (q11EdgeS000G006082F02LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G006082F02LogP5 := by
  have hBridge1 : q11EdgeS000G006082F02LogP5 = N3.frac (2196282774332678513591094517602999543198076848499877943248623575552659144042732495489014155496112269275201762649) (688144645372869033021665422603319145192243226663371162271873633084760237881572748603433587774115785513229593763888199001) := rfl
  have hBridge2 : q11EdgeS000G006082F02LogP4 = N3.frac (118399700632389621320849996333706544722617578704578408950187374407702036579124958097610081) (741555717796144803583141919071342543815857476710387938909667760828709276365131692884719590479201) := rfl
  have hBridge3 : q11EdgeS000G006082F02LogY = N3.frac (-136197402677) (963314225099) := rfl
  have hInt4 : (963314225099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (963314225099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (927974296278086841559801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-136197402677 : Int) * (-136197402677 : Int) * (927974296278086841559801 : Int) = (18549732495960886766329 : Int) * 963314225099 * 963314225099 := rfl
  have hBridge8 : (q11EdgeS000G006082F02LogY * q11EdgeS000G006082F02LogY) = N3.frac (18549732495960886766329) (927974296278086841559801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G006082F02LogY ^ 2) = (q11EdgeS000G006082F02LogY * q11EdgeS000G006082F02LogY) := pow_two q11EdgeS000G006082F02LogY
  have hBridge10 : (q11EdgeS000G006082F02LogY ^ 2) = N3.frac (18549732495960886766329) (927974296278086841559801) := hBridge9.trans hBridge8
  have hInt11 : (741555717796144803583141919071342543815857476710387938909667760828709276365131692884719590479201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (927974296278086841559801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (688144645372869033021665422603319145192243226663371162271873633084760237881572748603433587774115785513229593763888199001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (118399700632389621320849996333706544722617578704578408950187374407702036579124958097610081 : Int) * (18549732495960886766329 : Int) * (688144645372869033021665422603319145192243226663371162271873633084760237881572748603433587774115785513229593763888199001 : Int) = (2196282774332678513591094517602999543198076848499877943248623575552659144042732495489014155496112269275201762649 : Int) * 741555717796144803583141919071342543815857476710387938909667760828709276365131692884719590479201 * 927974296278086841559801 := rfl
  have hBridge15 : (q11EdgeS000G006082F02LogP4 * (q11EdgeS000G006082F02LogY ^ 2)) = N3.frac (2196282774332678513591094517602999543198076848499877943248623575552659144042732495489014155496112269275201762649) (688144645372869033021665422603319145192243226663371162271873633084760237881572748603433587774115785513229593763888199001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (688144645372869033021665422603319145192243226663371162271873633084760237881572748603433587774115785513229593763888199001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (688144645372869033021665422603319145192243226663371162271873633084760237881572748603433587774115785513229593763888199001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2196282774332678513591094517602999543198076848499877943248623575552659144042732495489014155496112269275201762649 : Int) * 688144645372869033021665422603319145192243226663371162271873633084760237881572748603433587774115785513229593763888199001 = (2196282774332678513591094517602999543198076848499877943248623575552659144042732495489014155496112269275201762649 : Int) * 688144645372869033021665422603319145192243226663371162271873633084760237881572748603433587774115785513229593763888199001 := rfl
  have hBridge19 : (q11EdgeS000G006082F02LogP4 * (q11EdgeS000G006082F02LogY ^ 2)) = q11EdgeS000G006082F02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G006082F02LogY ^ 2) 4 q11EdgeS000G006082F02LogP4 q11EdgeS000G006082F02LogP5 q11EdgeS000G006082F02LogP4_exact hBridge19
theorem q11EdgeS000G006082F02LogP6_exact : (q11EdgeS000G006082F02LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G006082F02LogP6 := by
  have hBridge1 : q11EdgeS000G006082F02LogP6 = N3.frac (40740457949358017616921637413594395224322868737379842097499445554891610192701309104141381047504823998961166335446423301555838583045521) (638580543027421769386511200411954650508342035363802200700170502718858251863636194227433230494597617502477037190555513974265287251985823529958801) := rfl
  have hBridge2 : q11EdgeS000G006082F02LogP5 = N3.frac (2196282774332678513591094517602999543198076848499877943248623575552659144042732495489014155496112269275201762649) (688144645372869033021665422603319145192243226663371162271873633084760237881572748603433587774115785513229593763888199001) := rfl
  have hBridge3 : q11EdgeS000G006082F02LogY = N3.frac (-136197402677) (963314225099) := rfl
  have hInt4 : (963314225099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (963314225099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (927974296278086841559801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-136197402677 : Int) * (-136197402677 : Int) * (927974296278086841559801 : Int) = (18549732495960886766329 : Int) * 963314225099 * 963314225099 := rfl
  have hBridge8 : (q11EdgeS000G006082F02LogY * q11EdgeS000G006082F02LogY) = N3.frac (18549732495960886766329) (927974296278086841559801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G006082F02LogY ^ 2) = (q11EdgeS000G006082F02LogY * q11EdgeS000G006082F02LogY) := pow_two q11EdgeS000G006082F02LogY
  have hBridge10 : (q11EdgeS000G006082F02LogY ^ 2) = N3.frac (18549732495960886766329) (927974296278086841559801) := hBridge9.trans hBridge8
  have hInt11 : (688144645372869033021665422603319145192243226663371162271873633084760237881572748603433587774115785513229593763888199001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (927974296278086841559801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (638580543027421769386511200411954650508342035363802200700170502718858251863636194227433230494597617502477037190555513974265287251985823529958801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2196282774332678513591094517602999543198076848499877943248623575552659144042732495489014155496112269275201762649 : Int) * (18549732495960886766329 : Int) * (638580543027421769386511200411954650508342035363802200700170502718858251863636194227433230494597617502477037190555513974265287251985823529958801 : Int) = (40740457949358017616921637413594395224322868737379842097499445554891610192701309104141381047504823998961166335446423301555838583045521 : Int) * 688144645372869033021665422603319145192243226663371162271873633084760237881572748603433587774115785513229593763888199001 * 927974296278086841559801 := rfl
  have hBridge15 : (q11EdgeS000G006082F02LogP5 * (q11EdgeS000G006082F02LogY ^ 2)) = N3.frac (40740457949358017616921637413594395224322868737379842097499445554891610192701309104141381047504823998961166335446423301555838583045521) (638580543027421769386511200411954650508342035363802200700170502718858251863636194227433230494597617502477037190555513974265287251985823529958801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (638580543027421769386511200411954650508342035363802200700170502718858251863636194227433230494597617502477037190555513974265287251985823529958801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (638580543027421769386511200411954650508342035363802200700170502718858251863636194227433230494597617502477037190555513974265287251985823529958801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (40740457949358017616921637413594395224322868737379842097499445554891610192701309104141381047504823998961166335446423301555838583045521 : Int) * 638580543027421769386511200411954650508342035363802200700170502718858251863636194227433230494597617502477037190555513974265287251985823529958801 = (40740457949358017616921637413594395224322868737379842097499445554891610192701309104141381047504823998961166335446423301555838583045521 : Int) * 638580543027421769386511200411954650508342035363802200700170502718858251863636194227433230494597617502477037190555513974265287251985823529958801 := rfl
  have hBridge19 : (q11EdgeS000G006082F02LogP5 * (q11EdgeS000G006082F02LogY ^ 2)) = q11EdgeS000G006082F02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G006082F02LogY ^ 2) 5 q11EdgeS000G006082F02LogP5 q11EdgeS000G006082F02LogP6 q11EdgeS000G006082F02LogP5_exact hBridge19
def q11EdgeS000G006082F02LogPositive : QI := ⟨((1748806483789 : Rat) / 549755813888), ((3497612967621 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G006082F02LogPositive_exact : logPos q11EdgeS000G006082F02LogArgument q11EdgeS000G006082F02LogK = q11EdgeS000G006082F02LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G006082F02LogArgument q11EdgeS000G006082F02LogK q11EdgeS000G006082F02LogDown q11EdgeS000G006082F02LogUp q11EdgeS000G006082F02LogY q11EdgeS000G006082F02LogH0 q11EdgeS000G006082F02LogP6 q11EdgeS000G006082F02LogPositive
    q11EdgeS000G006082F02LogDown_exact q11EdgeS000G006082F02LogUp_exact q11EdgeS000G006082F02LogY_exact q11EdgeS000G006082F02LogH0_exact q11EdgeS000G006082F02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G006082F02LogDown = N3.frac (413558411211) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G006082F02LogUp = N3.frac (827116822423) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G006082F02LogY = N3.frac (-136197402677) (963314225099) := rfl
  have hBridge7 : q11EdgeS000G006082F02LogH0 = N3.frac (342928900107468010921489410475822711424276895481904584754965750378404430007745098215800095551452880254479507582131445087764) (340631599459570171345724384188642976870160397198368725324577448376956317751378510558699625948187313829048648913124658505495) := rfl
  have hBridge8 : q11EdgeS000G006082F02LogP6 = N3.frac (40740457949358017616921637413594395224322868737379842097499445554891610192701309104141381047504823998961166335446423301555838583045521) (638580543027421769386511200411954650508342035363802200700170502718858251863636194227433230494597617502477037190555513974265287251985823529958801) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (413558411211 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 413558411210 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G006082F02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (963314225099 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 963314225098 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-136197402677 : Int) * 1 < (0 : Int) * 963314225099 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 136197402676 rfl
  have hBridge16 : q11EdgeS000G006082F02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G006082F02LogY) = N3.frac (136197402677) (963314225099) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-136197402677) (963314225099))
  have hInt18 : (963314225099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (340631599459570171345724384188642976870160397198368725324577448376956317751378510558699625948187313829048648913124658505495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (328135265277628786789521139181511577100047143362984619222921701942858350482841608037894519723379215344932325784119588979009915358419005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-136197402677 : Int) * (342928900107468010921489410475822711424276895481904584754965750378404430007745098215800095551452880254479507582131445087764 : Int) * (328135265277628786789521139181511577100047143362984619222921701942858350482841608037894519723379215344932325784119588979009915358419005 : Int) = (-46706025497517529258370327071166968000714208527496400696764545679631013278525521370470239857556304304410807727208231076562107113544228 : Int) * 963314225099 * 340631599459570171345724384188642976870160397198368725324577448376956317751378510558699625948187313829048648913124658505495 := rfl
  have hBridge22 : (q11EdgeS000G006082F02LogY * q11EdgeS000G006082F02LogH0) = N3.frac (-46706025497517529258370327071166968000714208527496400696764545679631013278525521370470239857556304304410807727208231076562107113544228) (328135265277628786789521139181511577100047143362984619222921701942858350482841608037894519723379215344932325784119588979009915358419005) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (328135265277628786789521139181511577100047143362984619222921701942858350482841608037894519723379215344932325784119588979009915358419005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (328135265277628786789521139181511577100047143362984619222921701942858350482841608037894519723379215344932325784119588979009915358419005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-46706025497517529258370327071166968000714208527496400696764545679631013278525521370470239857556304304410807727208231076562107113544228 : Int) * (328135265277628786789521139181511577100047143362984619222921701942858350482841608037894519723379215344932325784119588979009915358419005 : Int) = (-93412050995035058516740654142333936001428417054992801393529091359262026557051042740940479715112608608821615454416462153124214227088456 : Int) * 1 * 328135265277628786789521139181511577100047143362984619222921701942858350482841608037894519723379215344932325784119588979009915358419005 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G006082F02LogY * q11EdgeS000G006082F02LogH0)) = N3.frac (-93412050995035058516740654142333936001428417054992801393529091359262026557051042740940479715112608608821615454416462153124214227088456) (328135265277628786789521139181511577100047143362984619222921701942858350482841608037894519723379215344932325784119588979009915358419005) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (963314225099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (638580543027421769386511200411954650508342035363802200700170502718858251863636194227433230494597617502477037190555513974265287251985823529958801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (615153720969759429284410517647926383730372874231729571521795623063794209548040473058649299401665560410210266794261388945461031017001366742695623196710146299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (136197402677 : Int) * (40740457949358017616921637413594395224322868737379842097499445554891610192701309104141381047504823998961166335446423301555838583045521 : Int) * (615153720969759429284410517647926383730372874231729571521795623063794209548040473058649299401665560410210266794261388945461031017001366742695623196710146299 : Int) = (5548744556574099599010336179973504640317387498084736916055808281023810340504257762441789802865910580286527401074372972961396348095463928658259717 : Int) * 963314225099 * 638580543027421769386511200411954650508342035363802200700170502718858251863636194227433230494597617502477037190555513974265287251985823529958801 := rfl
  have hBridge32 : ((-q11EdgeS000G006082F02LogY) * q11EdgeS000G006082F02LogP6) = N3.frac (5548744556574099599010336179973504640317387498084736916055808281023810340504257762441789802865910580286527401074372972961396348095463928658259717) (615153720969759429284410517647926383730372874231729571521795623063794209548040473058649299401665560410210266794261388945461031017001366742695623196710146299) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (963314225099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (963314225099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (927974296278086841559801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-136197402677 : Int) * (-136197402677 : Int) * (927974296278086841559801 : Int) = (18549732495960886766329 : Int) * 963314225099 * 963314225099 := rfl
  have hBridge37 : (q11EdgeS000G006082F02LogY * q11EdgeS000G006082F02LogY) = N3.frac (18549732495960886766329) (927974296278086841559801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G006082F02LogY ^ 2) = (q11EdgeS000G006082F02LogY * q11EdgeS000G006082F02LogY) := pow_two q11EdgeS000G006082F02LogY
  have hBridge39 : (q11EdgeS000G006082F02LogY ^ 2) = N3.frac (18549732495960886766329) (927974296278086841559801) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (927974296278086841559801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (927974296278086841559801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 927974296278086841559801 - (18549732495960886766329 : Int) * 1) * (927974296278086841559801 : Int) = (909424563782125954793472 : Int) * 1 * 927974296278086841559801 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G006082F02LogY ^ 2)) = N3.frac (909424563782125954793472) (927974296278086841559801) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (615153720969759429284410517647926383730372874231729571521795623063794209548040473058649299401665560410210266794261388945461031017001366742695623196710146299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (927974296278086841559801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (602857112094221698502939535182617839556793170469357408616171088703371137256910985717862758447237655760428282626610861968673095822969992978859569245719625728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (909424563782125954793472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (5548744556574099599010336179973504640317387498084736916055808281023810340504257762441789802865910580286527401074372972961396348095463928658259717 : Int) * 927974296278086841559801 * (602857112094221698502939535182617839556793170469357408616171088703371137256910985717862758447237655760428282626610861968673095822969992978859569245719625728 : Int) = (5548744556574099599010336179973504640317387498084736916055808281023810340504257762441789802865910580286527401074372972961396348095463928658259717 : Int) * 615153720969759429284410517647926383730372874231729571521795623063794209548040473058649299401665560410210266794261388945461031017001366742695623196710146299 * (909424563782125954793472 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G006082F02LogY) * q11EdgeS000G006082F02LogP6) / ((1 : Rat) - (q11EdgeS000G006082F02LogY ^ 2))) = N3.frac (5548744556574099599010336179973504640317387498084736916055808281023810340504257762441789802865910580286527401074372972961396348095463928658259717) (602857112094221698502939535182617839556793170469357408616171088703371137256910985717862758447237655760428282626610861968673095822969992978859569245719625728) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (602857112094221698502939535182617839556793170469357408616171088703371137256910985717862758447237655760428282626610861968673095822969992978859569245719625728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (301428556047110849251469767591308919778396585234678704308085544351685568628455492858931379223618827880214141313305430984336547911484996489429784622859812864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (5548744556574099599010336179973504640317387498084736916055808281023810340504257762441789802865910580286527401074372972961396348095463928658259717 : Int) * (301428556047110849251469767591308919778396585234678704308085544351685568628455492858931379223618827880214141313305430984336547911484996489429784622859812864 : Int) = (5548744556574099599010336179973504640317387498084736916055808281023810340504257762441789802865910580286527401074372972961396348095463928658259717 : Int) * 1 * 602857112094221698502939535182617839556793170469357408616171088703371137256910985717862758447237655760428282626610861968673095822969992978859569245719625728 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G006082F02LogY) * q11EdgeS000G006082F02LogP6) / ((1 : Rat) - (q11EdgeS000G006082F02LogY ^ 2)))) = N3.frac (5548744556574099599010336179973504640317387498084736916055808281023810340504257762441789802865910580286527401074372972961396348095463928658259717) (301428556047110849251469767591308919778396585234678704308085544351685568628455492858931379223618827880214141313305430984336547911484996489429784622859812864) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge61 : (q11EdgeS000G006082F02LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS000G006082F02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS000G006082F02LogK : Rat) = N3.frac (5) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G006082F02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((827116822423 : Int) * 549755813888 - (413558411211 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS000G006082F02LogUp - q11EdgeS000G006082F02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (827116822422 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (413558411211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (827116822422 : Int) = (1 : Int) * 1099511627776 * (413558411211 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G006082F02LogUp - q11EdgeS000G006082F02LogDown) / q11EdgeS000G006082F02LogDown) = N3.frac (1) (827116822422) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (328135265277628786789521139181511577100047143362984619222921701942858350482841608037894519723379215344932325784119588979009915358419005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (301428556047110849251469767591308919778396585234678704308085544351685568628455492858931379223618827880214141313305430984336547911484996489429784622859812864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (1507142780235554246257348837956544598891982926173393521540427721758427843142277464294656896118094139401070706566527154921682739557424982447148923114299064320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-93412050995035058516740654142333936001428417054992801393529091359262026557051042740940479715112608608821615454416462153124214227088456 : Int) * 301428556047110849251469767591308919778396585234678704308085544351685568628455492858931379223618827880214141313305430984336547911484996489429784622859812864 - (5548744556574099599010336179973504640317387498084736916055808281023810340504257762441789802865910580286527401074372972961396348095463928658259717 : Int) * 328135265277628786789521139181511577100047143362984619222921701942858350482841608037894519723379215344932325784119588979009915358419005) * (1507142780235554246257348837956544598891982926173393521540427721758427843142277464294656896118094139401070706566527154921682739557424982447148923114299064320 : Int) = (-429046534008316767403954280372376158633308065430560242006724235730226832403012099931295828916531681943659134344360859706263538808505017349418914605833497369 : Int) * 328135265277628786789521139181511577100047143362984619222921701942858350482841608037894519723379215344932325784119588979009915358419005 * 301428556047110849251469767591308919778396585234678704308085544351685568628455492858931379223618827880214141313305430984336547911484996489429784622859812864 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G006082F02LogY * q11EdgeS000G006082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G006082F02LogY) * q11EdgeS000G006082F02LogP6) / ((1 : Rat) - (q11EdgeS000G006082F02LogY ^ 2))))) = N3.frac (-429046534008316767403954280372376158633308065430560242006724235730226832403012099931295828916531681943659134344360859706263538808505017349418914605833497369) (1507142780235554246257348837956544598891982926173393521540427721758427843142277464294656896118094139401070706566527154921682739557424982447148923114299064320) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G006082F02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (1507142780235554246257348837956544598891982926173393521540427721758427843142277464294656896118094139401070706566527154921682739557424982447148923114299064320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (28746467213355145383021332511073009469833048366039152556236795840424115050168561254399431154596216953298009997683089350160269538067340516036013090406400000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-429046534008316767403954280372376158633308065430560242006724235730226832403012099931295828916531681943659134344360859706263538808505017349418914605833497369 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 1507142780235554246257348837956544598891982926173393521540427721758427843142277464294656896118094139401070706566527154921682739557424982447148923114299064320) * (28746467213355145383021332511073009469833048366039152556236795840424115050168561254399431154596216953298009997683089350160269538067340516036013090406400000000000000000000 : Int) = (91444250299443086477671728114742281801150344488702335075522783984803351341390305053987831795410288683733584540137336324274412677283945768232111893814192985435595553182219 : Int) * 1507142780235554246257348837956544598891982926173393521540427721758427843142277464294656896118094139401070706566527154921682739557424982447148923114299064320 * 200000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G006082F02LogY * q11EdgeS000G006082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G006082F02LogY) * q11EdgeS000G006082F02LogP6) / ((1 : Rat) - (q11EdgeS000G006082F02LogY ^ 2))))) + ((q11EdgeS000G006082F02LogK : Rat) * L2.lo)) = N3.frac (91444250299443086477671728114742281801150344488702335075522783984803351341390305053987831795410288683733584540137336324274412677283945768232111893814192985435595553182219) (28746467213355145383021332511073009469833048366039152556236795840424115050168561254399431154596216953298009997683089350160269538067340516036013090406400000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (328135265277628786789521139181511577100047143362984619222921701942858350482841608037894519723379215344932325784119588979009915358419005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (301428556047110849251469767591308919778396585234678704308085544351685568628455492858931379223618827880214141313305430984336547911484996489429784622859812864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (1507142780235554246257348837956544598891982926173393521540427721758427843142277464294656896118094139401070706566527154921682739557424982447148923114299064320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-93412050995035058516740654142333936001428417054992801393529091359262026557051042740940479715112608608821615454416462153124214227088456 : Int) * 301428556047110849251469767591308919778396585234678704308085544351685568628455492858931379223618827880214141313305430984336547911484996489429784622859812864 + (5548744556574099599010336179973504640317387498084736916055808281023810340504257762441789802865910580286527401074372972961396348095463928658259717 : Int) * 328135265277628786789521139181511577100047143362984619222921701942858350482841608037894519723379215344932325784119588979009915358419005) * (1507142780235554246257348837956544598891982926173393521540427721758427843142277464294656896118094139401070706566527154921682739557424982447148923114299064320 : Int) = (-429046533952829321838213284382272796833573019027386367025876866569668749592773996526253251292113783915000028541495585695519809078891053868464275319250900199 : Int) * 328135265277628786789521139181511577100047143362984619222921701942858350482841608037894519723379215344932325784119588979009915358419005 * 301428556047110849251469767591308919778396585234678704308085544351685568628455492858931379223618827880214141313305430984336547911484996489429784622859812864 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G006082F02LogY * q11EdgeS000G006082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G006082F02LogY) * q11EdgeS000G006082F02LogP6) / ((1 : Rat) - (q11EdgeS000G006082F02LogY ^ 2))))) = N3.frac (-429046533952829321838213284382272796833573019027386367025876866569668749592773996526253251292113783915000028541495585695519809078891053868464275319250900199) (1507142780235554246257348837956544598891982926173393521540427721758427843142277464294656896118094139401070706566527154921682739557424982447148923114299064320) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (1507142780235554246257348837956544598891982926173393521540427721758427843142277464294656896118094139401070706566527154921682739557424982447148923114299064320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (827116822422 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (502380926745184748752449612652181532963994308724464507180142573919475947714092488098218965372698046467023568855509051640560913185808327482382974371433021440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-429046533952829321838213284382272796833573019027386367025876866569668749592773996526253251292113783915000028541495585695519809078891053868464275319250900199 : Int) * 827116822422 + (1 : Int) * 1507142780235554246257348837956544598891982926173393521540427721758427843142277464294656896118094139401070706566527154921682739557424982447148923114299064320) * (502380926745184748752449612652181532963994308724464507180142573919475947714092488098218965372698046467023568855509051640560913185808327482382974371433021440 : Int) = (-143015511317002385832171910955841062862300390776028685035215901561089168751945223611987475191627613545954820257422380115955325476045571387244692341007195213 : Int) * 1507142780235554246257348837956544598891982926173393521540427721758427843142277464294656896118094139401070706566527154921682739557424982447148923114299064320 * 827116822422 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G006082F02LogY * q11EdgeS000G006082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G006082F02LogY) * q11EdgeS000G006082F02LogP6) / ((1 : Rat) - (q11EdgeS000G006082F02LogY ^ 2))))) + ((q11EdgeS000G006082F02LogUp - q11EdgeS000G006082F02LogDown) / q11EdgeS000G006082F02LogDown)) = N3.frac (-143015511317002385832171910955841062862300390776028685035215901561089168751945223611987475191627613545954820257422380115955325476045571387244692341007195213) (502380926745184748752449612652181532963994308724464507180142573919475947714092488098218965372698046467023568855509051640560913185808327482382974371433021440) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G006082F02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (502380926745184748752449612652181532963994308724464507180142573919475947714092488098218965372698046467023568855509051640560913185808327482382974371433021440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (9582155737785048461007110837024336489944349455346384185412265280141371683389520418133143718198738984432669999227696450053423179355780172012004363468800000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-143015511317002385832171910955841062862300390776028685035215901561089168751945223611987475191627613545954820257422380115955325476045571387244692341007195213 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 502380926745184748752449612652181532963994308724464507180142573919475947714092488098218965372698046467023568855509051640560913185808327482382974371433021440) * (9582155737785048461007110837024336489944349455346384185412265280141371683389520418133143718198738984432669999227696450053423179355780172012004363468800000000000000000000 : Int) = (30481416766845393512951722211127159661444631057876166630446786134467342634597540495037350833845565617682134724875364740584826426747547625578441615670551286297108311680167 : Int) * 502380926745184748752449612652181532963994308724464507180142573919475947714092488098218965372698046467023568855509051640560913185808327482382974371433021440 * 100000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G006082F02LogY * q11EdgeS000G006082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G006082F02LogY) * q11EdgeS000G006082F02LogP6) / ((1 : Rat) - (q11EdgeS000G006082F02LogY ^ 2))))) + ((q11EdgeS000G006082F02LogUp - q11EdgeS000G006082F02LogDown) / q11EdgeS000G006082F02LogDown)) + ((q11EdgeS000G006082F02LogK : Rat) * L2.hi)) = N3.frac (30481416766845393512951722211127159661444631057876166630446786134467342634597540495037350833845565617682134724875364740584826426747547625578441615670551286297108311680167) (9582155737785048461007110837024336489944349455346384185412265280141371683389520418133143718198738984432669999227696450053423179355780172012004363468800000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (28746467213355145383021332511073009469833048366039152556236795840424115050168561254399431154596216953298009997683089350160269538067340516036013090406400000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (3497612967578 : Int) * 28746467213355145383021332511073009469833048366039152556236795840424115050168561254399431154596216953298009997683089350160269538067340516036013090406400000000000000000000 ≤ (91444250299443086477671728114742281801150344488702335075522783984803351341390305053987831795410288683733584540137336324274412677283945768232111893814192985435595553182219 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9873322189507798281230769113251654316050514864592081802440905897533514736695888686073844073019408647448022094744155954775289086042535905829888664393527091368789429714944 rfl
  have hInt115 : (91444250299443086477671728114742281801150344488702335075522783984803351341390305053987831795410288683733584540137336324274412677283945768232111893814192985435595553182219 : Int) * 1099511627776 < ((3497612967578 : Int)+1) * 28746467213355145383021332511073009469833048366039152556236795840424115050168561254399431154596216953298009997683089350160269538067340516036013090406400000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18873145023847347101790563397821355153782533501447070753795889942890600313472672568325587081576808305849987902938933395384980452024804610206124426012872908631210570285055 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G006082F02LogY * q11EdgeS000G006082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G006082F02LogY) * q11EdgeS000G006082F02LogP6) / ((1 : Rat) - (q11EdgeS000G006082F02LogY ^ 2))))) + ((q11EdgeS000G006082F02LogK : Rat) * L2.lo))) = N3.frac (3497612967578) 1099511627776 := root129_rdn_cert (3497612967578 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (9582155737785048461007110837024336489944349455346384185412265280141371683389520418133143718198738984432669999227696450053423179355780172012004363468800000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((3497612967621 : Int)-1) * 9582155737785048461007110837024336489944349455346384185412265280141371683389520418133143718198738984432669999227696450053423179355780172012004363468800000000000000000000 < (30481416766845393512951722211127159661444631057876166630446786134467342634597540495037350833845565617682134724875364740584826426747547625578441615670551286297108311680167 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1463776584224238252045538322720974976791371501129385233981052202010554269346404751276305813766941423319715874245920793351907984575466442808549263568163337239571665518591 rfl
  have hInt119 : (30481416766845393512951722211127159661444631057876166630446786134467342634597540495037350833845565617682134724875364740584826426747547625578441615670551286297108311680167 : Int) * 1099511627776 ≤ (3497612967621 : Int) * 9582155737785048461007110837024336489944349455346384185412265280141371683389520418133143718198738984432669999227696450053423179355780172012004363468800000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8118379153560810208961572514303361513152977954216998951431213078130817414043115666856837904431797561112954124981775656701515194780313729203455099900636662760428334481408 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G006082F02LogY * q11EdgeS000G006082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G006082F02LogY) * q11EdgeS000G006082F02LogP6) / ((1 : Rat) - (q11EdgeS000G006082F02LogY ^ 2))))) + ((q11EdgeS000G006082F02LogUp - q11EdgeS000G006082F02LogDown) / q11EdgeS000G006082F02LogDown)) + ((q11EdgeS000G006082F02LogK : Rat) * L2.hi))) = N3.frac (3497612967621) 1099511627776 := root129_rup_cert (3497612967621 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G006082F02LogPositive.lo = N3.frac (1748806483789) (549755813888) := rfl
  have hBridge122 : q11EdgeS000G006082F02LogPositive.hi = N3.frac (3497612967621) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (3497612967578 : Int) * 549755813888 = (1748806483789 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G006082F02LogY * q11EdgeS000G006082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G006082F02LogY) * q11EdgeS000G006082F02LogP6) / ((1 : Rat) - (q11EdgeS000G006082F02LogY ^ 2))))) + ((q11EdgeS000G006082F02LogK : Rat) * L2.lo))) = q11EdgeS000G006082F02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (3497612967621 : Int) * 1099511627776 = (3497612967621 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G006082F02LogY * q11EdgeS000G006082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G006082F02LogY) * q11EdgeS000G006082F02LogP6) / ((1 : Rat) - (q11EdgeS000G006082F02LogY ^ 2))))) + ((q11EdgeS000G006082F02LogUp - q11EdgeS000G006082F02LogDown) / q11EdgeS000G006082F02LogDown)) + ((q11EdgeS000G006082F02LogK : Rat) * L2.hi))) = q11EdgeS000G006082F02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G006082F02LogValue : QI := ⟨((1748806483789 : Rat) / 549755813888), ((3497612967621 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G006082F02LogValue_exact : logI q11EdgeS000G006082F02LogArgument = q11EdgeS000G006082F02LogValue := by
  refine q11LogI082_exact q11EdgeS000G006082F02LogArgument q11EdgeS000G006082F02LogK q11EdgeS000G006082F02LogPositive q11EdgeS000G006082F02LogValue q11EdgeS000G006082F02LogK_exact q11EdgeS000G006082F02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G006082F02LogArgument = N3.frac (601836610376246383186631706536068645483591481) (25001242765487248743070321215970812025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25001242765487248743070321215970812025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25001242765487248743070321215970812024999999 rfl
  have hInt7 : (0 : Int) * 25001242765487248743070321215970812025000000 < (601836610376246383186631706536068645483591481 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 601836610376246383186631706536068645483591480 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G006082F02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G006082F02LogPositive.lo = N3.frac (1748806483789) (549755813888) := rfl
  have hBridge10 : q11EdgeS000G006082F02LogPositive.hi = N3.frac (3497612967621) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G006082F02LogValue.lo = N3.frac (1748806483789) (549755813888) := rfl
  have hBridge12 : q11EdgeS000G006082F02LogValue.hi = N3.frac (3497612967621) (1099511627776) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1748806483789 : Int) * 549755813888 = (1748806483789 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS000G006082F02LogPositive.lo = q11EdgeS000G006082F02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3497612967621 : Int) * 1099511627776 = (3497612967621 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G006082F02LogPositive.hi = q11EdgeS000G006082F02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G006082F02AtanMagnitude : Rat := ((24532292021405097572309 : Rat) / 57083734550000000000)
def q11EdgeS000G006082F02AtanReduced : Rat := ((57083734550000000000 : Rat) / 24532292021405097572309)
def q11EdgeS000G006082F02AtanRatio : Rat := ((57083734550000000000 : Rat) / 24532292021405097572309)
def q11EdgeS000G006082F02AtanDown : Rat := ((639608295 : Rat) / 274877906944)
def q11EdgeS000G006082F02AtanUp : Rat := ((2558433181 : Rat) / 1099511627776)
def q11EdgeS000G006082F02AtanIndex : Nat := 0
theorem q11EdgeS000G006082F02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G006082F02AtanArgument = q11EdgeS000G006082F02AtanMagnitude := by
  have hBridge1 : q11EdgeS000G006082F02AtanArgument = N3.frac (24532292021405097572309) (57083734550000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (57083734550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 57083734549999999999 rfl
  have hInt5 : (0 : Int) * 57083734550000000000 ≤ (24532292021405097572309 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24532292021405097572309 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G006082F02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G006082F02AtanMagnitude = N3.frac (24532292021405097572309) (57083734550000000000) := rfl
  have hInt8 : (57083734550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (57083734550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (24532292021405097572309 : Int) * 57083734550000000000 = (24532292021405097572309 : Int) * 57083734550000000000 := rfl
  have hBridge11 : q11EdgeS000G006082F02AtanArgument = q11EdgeS000G006082F02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G006082F02AtanReduced_exact : q11AtanPArg082 q11EdgeS000G006082F02AtanMagnitude = q11EdgeS000G006082F02AtanReduced := by
  have hBridge1 : q11EdgeS000G006082F02AtanMagnitude = N3.frac (24532292021405097572309) (57083734550000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (57083734550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 57083734549999999999 rfl
  have hInt5 : (1 : Int) * 57083734550000000000 < (24532292021405097572309 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24475208286855097572308 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G006082F02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (57083734550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (24532292021405097572309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (24532292021405097572309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 57083734550000000000 * (24532292021405097572309 : Int) = (57083734550000000000 : Int) * 1 * (24532292021405097572309 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G006082F02AtanMagnitude) = N3.frac (57083734550000000000) (24532292021405097572309) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G006082F02AtanReduced = N3.frac (57083734550000000000) (24532292021405097572309) := rfl
  have hInt14 : (24532292021405097572309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (24532292021405097572309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (57083734550000000000 : Int) * 24532292021405097572309 = (57083734550000000000 : Int) * 24532292021405097572309 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G006082F02AtanMagnitude) = q11EdgeS000G006082F02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G006082F02AtanIndex_exact : atIdx q11EdgeS000G006082F02AtanReduced = q11EdgeS000G006082F02AtanIndex := by
  have hBridge1 : q11EdgeS000G006082F02AtanReduced = N3.frac (57083734550000000000) (24532292021405097572309) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (24532292021405097572309 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24532292021405097572308 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (57083734550000000000 : Int) * 8 < (1 : Int) * 24532292021405097572309 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24075622145005097572308 rfl
  have hBridge13 : q11EdgeS000G006082F02AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G006082F02AtanIndex]
theorem q11EdgeS000G006082F02AtanRatio_exact : (q11EdgeS000G006082F02AtanReduced - (q11EdgeS000G006082F02AtanIndex : Rat) / 4) / (1 + q11EdgeS000G006082F02AtanReduced * ((q11EdgeS000G006082F02AtanIndex : Rat) / 4)) = q11EdgeS000G006082F02AtanRatio := by
  have hBridge1 : q11EdgeS000G006082F02AtanReduced = N3.frac (57083734550000000000) (24532292021405097572309) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G006082F02AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G006082F02AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G006082F02AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G006082F02AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (24532292021405097572309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (24532292021405097572309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((57083734550000000000 : Int) * 1 - (0 : Int) * 24532292021405097572309) * (24532292021405097572309 : Int) = (57083734550000000000 : Int) * 24532292021405097572309 * 1 := rfl
  have hBridge16 : (q11EdgeS000G006082F02AtanReduced - ((q11EdgeS000G006082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (57083734550000000000) (24532292021405097572309) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (24532292021405097572309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (57083734550000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 24532292021405097572309 * 1 := rfl
  have hBridge22 : (q11EdgeS000G006082F02AtanReduced * ((q11EdgeS000G006082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G006082F02AtanReduced * ((q11EdgeS000G006082F02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (24532292021405097572309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (24532292021405097572309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (57083734550000000000 : Int) * 1 * (24532292021405097572309 : Int) = (57083734550000000000 : Int) * 24532292021405097572309 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G006082F02AtanReduced - ((q11EdgeS000G006082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G006082F02AtanReduced * ((q11EdgeS000G006082F02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (57083734550000000000) (24532292021405097572309) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G006082F02AtanRatio = N3.frac (57083734550000000000) (24532292021405097572309) := rfl
  have hInt35 : (24532292021405097572309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (24532292021405097572309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (57083734550000000000 : Int) * 24532292021405097572309 = (57083734550000000000 : Int) * 24532292021405097572309 := rfl
  have hBridge38 : ((q11EdgeS000G006082F02AtanReduced - ((q11EdgeS000G006082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G006082F02AtanReduced * ((q11EdgeS000G006082F02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G006082F02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G006082F02AtanDown_exact : rdn q11EdgeS000G006082F02AtanRatio = q11EdgeS000G006082F02AtanDown := by
  have hBridge1 : q11EdgeS000G006082F02AtanRatio = N3.frac (57083734550000000000) (24532292021405097572309) := rfl
  have hInt2 : 0 < (24532292021405097572309 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (2558433180 : Int) * 24532292021405097572309 ≤ (57083734550000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5591519010667205187380 rfl
  have hInt4 : (57083734550000000000 : Int) * 1099511627776 < ((2558433180 : Int)+1) * 24532292021405097572309 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18940773010737892384928 rfl
  have hBridge5 : (rdn q11EdgeS000G006082F02AtanRatio) = N3.frac (2558433180) 1099511627776 := root129_rdn_cert (2558433180 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G006082F02AtanDown = N3.frac (639608295) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2558433180 : Int) * 274877906944 = (639608295 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G006082F02AtanRatio) = q11EdgeS000G006082F02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G006082F02AtanUp_exact : rup q11EdgeS000G006082F02AtanRatio = q11EdgeS000G006082F02AtanUp := by
  have hBridge1 : q11EdgeS000G006082F02AtanRatio = N3.frac (57083734550000000000) (24532292021405097572309) := rfl
  have hInt2 : 0 < (24532292021405097572309 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((2558433181 : Int)-1) * 24532292021405097572309 < (57083734550000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5591519010667205187379 rfl
  have hInt4 : (57083734550000000000 : Int) * 1099511627776 ≤ (2558433181 : Int) * 24532292021405097572309 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18940773010737892384929 rfl
  have hBridge5 : (rup q11EdgeS000G006082F02AtanRatio) = N3.frac (2558433181) 1099511627776 := root129_rup_cert (2558433181 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G006082F02AtanUp = N3.frac (2558433181) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2558433181 : Int) * 1099511627776 = (2558433181 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G006082F02AtanRatio) = q11EdgeS000G006082F02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G006082F02AtanH0 : Rat := ((189621812592639324924660816620365434287909377974273113913957833836854286257251078260440348662510726597446762458769577 : Rat) / (77 * 2 ^ 380))
def q11EdgeS000G006082F02AtanH1 : Rat := ((2509620170031065980721001224213611009391147703592480390252900908309664810315411803692339608277 : Rat) / (231 * 2 ^ 304))
def q11EdgeS000G006082F02AtanH2 : Rat := ((33214525839709582245408439471154109855101960843864626602007408589120237 : Rat) / (385 * 2 ^ 228))
def q11EdgeS000G006082F02AtanH3 : Rat := ((62798634022628456902103449398356255104024334631 : Rat) / (77 * 2 ^ 152))
def q11EdgeS000G006082F02AtanH4 : Rat := ((831132819096118262347271 : Rat) / (99 * 2 ^ 76))
def q11EdgeS000G006082F02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G006082F02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G006082F02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G006082F02AtanP1 : Rat := ((409098771032807025 : Rat) / (1 * 2 ^ 76))
def q11EdgeS000G006082F02AtanP2 : Rat := ((167361804460553068216408850889350625 : Rat) / (1 * 2 ^ 152))
def q11EdgeS000G006082F02AtanP3 : Rat := ((68467508522645221090594498955158028256930073188140625 : Rat) / (1 * 2 ^ 228))
def q11EdgeS000G006082F02AtanP4 : Rat := ((28009973592292400880975624016365594462777708486184192797007034187890625 : Rat) / (1 * 2 ^ 304))
def q11EdgeS000G006082F02AtanP5 : Rat := ((11458845773268200176938121669065437902902272254574433604631587132317267465699857431640625 : Rat) / (1 * 2 ^ 380))
def q11EdgeS000G006082F02AtanP6 : Rat := ((4687799723298495985522122292772952745704208460370262334088512011238397097135707231838298066428144775390625 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS000G006082F02AtanH6_exact : hsum (-q11EdgeS000G006082F02AtanDown ^ 2) 6 0 = q11EdgeS000G006082F02AtanH6 := by
  have hBridge1 : q11EdgeS000G006082F02AtanDown = N3.frac (639608295) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (639608295 : Int) * (639608295 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (409098771032807025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G006082F02AtanDown * q11EdgeS000G006082F02AtanDown) = N3.frac (409098771032807025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G006082F02AtanDown ^ 2) = (q11EdgeS000G006082F02AtanDown * q11EdgeS000G006082F02AtanDown) := pow_two q11EdgeS000G006082F02AtanDown
  have hBridge8 : (q11EdgeS000G006082F02AtanDown ^ 2) = N3.frac (409098771032807025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G006082F02AtanDown ^ 2)) = N3.frac (-409098771032807025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (409098771032807025) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G006082F02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G006082F02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G006082F02AtanH5_exact : hsum (-q11EdgeS000G006082F02AtanDown ^ 2) 5 1 = q11EdgeS000G006082F02AtanH5 := by
  have hBridge1 : q11EdgeS000G006082F02AtanDown = N3.frac (639608295) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (639608295 : Int) * (639608295 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (409098771032807025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G006082F02AtanDown * q11EdgeS000G006082F02AtanDown) = N3.frac (409098771032807025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G006082F02AtanDown ^ 2) = (q11EdgeS000G006082F02AtanDown * q11EdgeS000G006082F02AtanDown) := pow_two q11EdgeS000G006082F02AtanDown
  have hBridge8 : (q11EdgeS000G006082F02AtanDown ^ 2) = N3.frac (409098771032807025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G006082F02AtanDown ^ 2)) = N3.frac (-409098771032807025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (409098771032807025) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G006082F02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G006082F02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-409098771032807025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G006082F02AtanDown ^ 2)) * q11EdgeS000G006082F02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G006082F02AtanDown ^ 2)) * q11EdgeS000G006082F02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G006082F02AtanDown ^ 2)) * q11EdgeS000G006082F02AtanH6)) = q11EdgeS000G006082F02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G006082F02AtanDown ^ 2) 5 0 q11EdgeS000G006082F02AtanH6 q11EdgeS000G006082F02AtanH5 q11EdgeS000G006082F02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_21e8def77ef8d6fc : q11EdgeS000G006082F02AtanH4 = N3.frac (831132819096118262347271) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS000G006082F02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G006082F02AtanH4_exact : hsum (-q11EdgeS000G006082F02AtanDown ^ 2) 4 2 = q11EdgeS000G006082F02AtanH4 := by
  have hBridge1 : q11EdgeS000G006082F02AtanDown = N3.frac (639608295) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (639608295 : Int) * (639608295 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (409098771032807025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G006082F02AtanDown * q11EdgeS000G006082F02AtanDown) = N3.frac (409098771032807025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G006082F02AtanDown ^ 2) = (q11EdgeS000G006082F02AtanDown * q11EdgeS000G006082F02AtanDown) := pow_two q11EdgeS000G006082F02AtanDown
  have hBridge8 : (q11EdgeS000G006082F02AtanDown ^ 2) = N3.frac (409098771032807025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G006082F02AtanDown ^ 2)) = N3.frac (-409098771032807025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (409098771032807025) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G006082F02AtanH4 = N3.frac (831132819096118262347271) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_21e8def77ef8d6fc
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G006082F02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-409098771032807025 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-409098771032807025 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G006082F02AtanDown ^ 2)) * q11EdgeS000G006082F02AtanH5) = N3.frac (-409098771032807025) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-409098771032807025 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (831132819096118262347271 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G006082F02AtanDown ^ 2)) * q11EdgeS000G006082F02AtanH5)) = N3.frac (831132819096118262347271) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (831132819096118262347271 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (831132819096118262347271 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G006082F02AtanDown ^ 2)) * q11EdgeS000G006082F02AtanH5)) = q11EdgeS000G006082F02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G006082F02AtanDown ^ 2) 4 1 q11EdgeS000G006082F02AtanH5 q11EdgeS000G006082F02AtanH4 q11EdgeS000G006082F02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_5c48cd988180951e : q11EdgeS000G006082F02AtanH3 = N3.frac (62798634022628456902103449398356255104024334631) (((77 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS000G006082F02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G006082F02AtanH3_exact : hsum (-q11EdgeS000G006082F02AtanDown ^ 2) 3 3 = q11EdgeS000G006082F02AtanH3 := by
  have hBridge1 : q11EdgeS000G006082F02AtanDown = N3.frac (639608295) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (639608295 : Int) * (639608295 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (409098771032807025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G006082F02AtanDown * q11EdgeS000G006082F02AtanDown) = N3.frac (409098771032807025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G006082F02AtanDown ^ 2) = (q11EdgeS000G006082F02AtanDown * q11EdgeS000G006082F02AtanDown) := pow_two q11EdgeS000G006082F02AtanDown
  have hBridge8 : (q11EdgeS000G006082F02AtanDown ^ 2) = N3.frac (409098771032807025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G006082F02AtanDown ^ 2)) = N3.frac (-409098771032807025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (409098771032807025) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G006082F02AtanH3 = N3.frac (62798634022628456902103449398356255104024334631) (((77 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_5c48cd988180951e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G006082F02AtanH4 = N3.frac (831132819096118262347271) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_21e8def77ef8d6fc
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-409098771032807025 : Int) * (831132819096118262347271 : Int) * (((11 * 2 ^ 152 : Nat) : Int) : Int) = (-37779490539694923019036774504413830930975 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G006082F02AtanDown ^ 2)) * q11EdgeS000G006082F02AtanH4) = N3.frac (-37779490539694923019036774504413830930975) (((11 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 152 : Nat) : Int) + (-37779490539694923019036774504413830930975 : Int) * 7) * (((77 * 2 ^ 152 : Nat) : Int) : Int) = (62798634022628456902103449398356255104024334631 : Int) * 7 * ((11 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G006082F02AtanDown ^ 2)) * q11EdgeS000G006082F02AtanH4)) = N3.frac (62798634022628456902103449398356255104024334631) (((77 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (62798634022628456902103449398356255104024334631 : Int) * ((77 * 2 ^ 152 : Nat) : Int) = (62798634022628456902103449398356255104024334631 : Int) * ((77 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G006082F02AtanDown ^ 2)) * q11EdgeS000G006082F02AtanH4)) = q11EdgeS000G006082F02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G006082F02AtanDown ^ 2) 3 2 q11EdgeS000G006082F02AtanH4 q11EdgeS000G006082F02AtanH3 q11EdgeS000G006082F02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_b715ef70cff1f5d9 : q11EdgeS000G006082F02AtanH2 = N3.frac (33214525839709582245408439471154109855101960843864626602007408589120237) (((385 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS000G006082F02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G006082F02AtanH2_exact : hsum (-q11EdgeS000G006082F02AtanDown ^ 2) 2 4 = q11EdgeS000G006082F02AtanH2 := by
  have hBridge1 : q11EdgeS000G006082F02AtanDown = N3.frac (639608295) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (639608295 : Int) * (639608295 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (409098771032807025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G006082F02AtanDown * q11EdgeS000G006082F02AtanDown) = N3.frac (409098771032807025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G006082F02AtanDown ^ 2) = (q11EdgeS000G006082F02AtanDown * q11EdgeS000G006082F02AtanDown) := pow_two q11EdgeS000G006082F02AtanDown
  have hBridge8 : (q11EdgeS000G006082F02AtanDown ^ 2) = N3.frac (409098771032807025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G006082F02AtanDown ^ 2)) = N3.frac (-409098771032807025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (409098771032807025) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G006082F02AtanH2 = N3.frac (33214525839709582245408439471154109855101960843864626602007408589120237) (((385 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_b715ef70cff1f5d9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G006082F02AtanH3 = N3.frac (62798634022628456902103449398356255104024334631) (((77 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_5c48cd988180951e
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-409098771032807025 : Int) * (62798634022628456902103449398356255104024334631 : Int) * (((77 * 2 ^ 228 : Nat) : Int) : Int) = (-25690844001196324264623210815026963800216941071738942447847582775 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((77 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G006082F02AtanDown ^ 2)) * q11EdgeS000G006082F02AtanH3) = N3.frac (-25690844001196324264623210815026963800216941071738942447847582775) (((77 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 228 : Nat) : Int) + (-25690844001196324264623210815026963800216941071738942447847582775 : Int) * 5) * (((385 * 2 ^ 228 : Nat) : Int) : Int) = (33214525839709582245408439471154109855101960843864626602007408589120237 : Int) * 5 * ((77 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G006082F02AtanDown ^ 2)) * q11EdgeS000G006082F02AtanH3)) = N3.frac (33214525839709582245408439471154109855101960843864626602007408589120237) (((385 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (33214525839709582245408439471154109855101960843864626602007408589120237 : Int) * ((385 * 2 ^ 228 : Nat) : Int) = (33214525839709582245408439471154109855101960843864626602007408589120237 : Int) * ((385 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G006082F02AtanDown ^ 2)) * q11EdgeS000G006082F02AtanH3)) = q11EdgeS000G006082F02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G006082F02AtanDown ^ 2) 2 3 q11EdgeS000G006082F02AtanH3 q11EdgeS000G006082F02AtanH2 q11EdgeS000G006082F02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_5c87bc3a8f8f0f46 : q11EdgeS000G006082F02AtanH1 = N3.frac (2509620170031065980721001224213611009391147703592480390252900908309664810315411803692339608277) (((231 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS000G006082F02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G006082F02AtanH1_exact : hsum (-q11EdgeS000G006082F02AtanDown ^ 2) 1 5 = q11EdgeS000G006082F02AtanH1 := by
  have hBridge1 : q11EdgeS000G006082F02AtanDown = N3.frac (639608295) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (639608295 : Int) * (639608295 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (409098771032807025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G006082F02AtanDown * q11EdgeS000G006082F02AtanDown) = N3.frac (409098771032807025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G006082F02AtanDown ^ 2) = (q11EdgeS000G006082F02AtanDown * q11EdgeS000G006082F02AtanDown) := pow_two q11EdgeS000G006082F02AtanDown
  have hBridge8 : (q11EdgeS000G006082F02AtanDown ^ 2) = N3.frac (409098771032807025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G006082F02AtanDown ^ 2)) = N3.frac (-409098771032807025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (409098771032807025) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G006082F02AtanH1 = N3.frac (2509620170031065980721001224213611009391147703592480390252900908309664810315411803692339608277) (((231 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_5c87bc3a8f8f0f46
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G006082F02AtanH2 = N3.frac (33214525839709582245408439471154109855101960843864626602007408589120237) (((385 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_b715ef70cff1f5d9
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((77 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-409098771032807025 : Int) * (33214525839709582245408439471154109855101960843864626602007408589120237 : Int) * (((77 * 2 ^ 304 : Nat) : Int) : Int) = (-2717604340292520574621302247628341420452467984356843608041764977650331006339441868652985 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((385 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G006082F02AtanDown ^ 2)) * q11EdgeS000G006082F02AtanH2) = N3.frac (-2717604340292520574621302247628341420452467984356843608041764977650331006339441868652985) (((77 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((231 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 304 : Nat) : Int) + (-2717604340292520574621302247628341420452467984356843608041764977650331006339441868652985 : Int) * 3) * (((231 * 2 ^ 304 : Nat) : Int) : Int) = (2509620170031065980721001224213611009391147703592480390252900908309664810315411803692339608277 : Int) * 3 * ((77 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G006082F02AtanDown ^ 2)) * q11EdgeS000G006082F02AtanH2)) = N3.frac (2509620170031065980721001224213611009391147703592480390252900908309664810315411803692339608277) (((231 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((231 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt31 : (((231 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt32 : (2509620170031065980721001224213611009391147703592480390252900908309664810315411803692339608277 : Int) * ((231 * 2 ^ 304 : Nat) : Int) = (2509620170031065980721001224213611009391147703592480390252900908309664810315411803692339608277 : Int) * ((231 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G006082F02AtanDown ^ 2)) * q11EdgeS000G006082F02AtanH2)) = q11EdgeS000G006082F02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G006082F02AtanDown ^ 2) 1 4 q11EdgeS000G006082F02AtanH2 q11EdgeS000G006082F02AtanH1 q11EdgeS000G006082F02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_387a239872131ded : q11EdgeS000G006082F02AtanH0 = N3.frac (189621812592639324924660816620365434287909377974273113913957833836854286257251078260440348662510726597446762458769577) (((77 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS000G006082F02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G006082F02AtanH0_exact : hsum (-q11EdgeS000G006082F02AtanDown ^ 2) 0 6 = q11EdgeS000G006082F02AtanH0 := by
  have hBridge1 : q11EdgeS000G006082F02AtanDown = N3.frac (639608295) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (639608295 : Int) * (639608295 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (409098771032807025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G006082F02AtanDown * q11EdgeS000G006082F02AtanDown) = N3.frac (409098771032807025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G006082F02AtanDown ^ 2) = (q11EdgeS000G006082F02AtanDown * q11EdgeS000G006082F02AtanDown) := pow_two q11EdgeS000G006082F02AtanDown
  have hBridge8 : (q11EdgeS000G006082F02AtanDown ^ 2) = N3.frac (409098771032807025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G006082F02AtanDown ^ 2)) = N3.frac (-409098771032807025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (409098771032807025) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G006082F02AtanH0 = N3.frac (189621812592639324924660816620365434287909377974273113913957833836854286257251078260440348662510726597446762458769577) (((77 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_387a239872131ded
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G006082F02AtanH1 = N3.frac (2509620170031065980721001224213611009391147703592480390252900908309664810315411803692339608277) (((231 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_5c87bc3a8f8f0f46
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((231 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt22 : (((77 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-409098771032807025 : Int) * (2509620170031065980721001224213611009391147703592480390252900908309664810315411803692339608277 : Int) * (((77 * 2 ^ 380 : Nat) : Int) : Int) = (-342227509106284432063861575707149036867264841848175543328171078249768079247806990807689122929923935134744581975 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((231 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G006082F02AtanDown ^ 2)) * q11EdgeS000G006082F02AtanH1) = N3.frac (-342227509106284432063861575707149036867264841848175543328171078249768079247806990807689122929923935134744581975) (((77 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((77 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 380 : Nat) : Int) + (-342227509106284432063861575707149036867264841848175543328171078249768079247806990807689122929923935134744581975 : Int) * 1) * (((77 * 2 ^ 380 : Nat) : Int) : Int) = (189621812592639324924660816620365434287909377974273113913957833836854286257251078260440348662510726597446762458769577 : Int) * 1 * ((77 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G006082F02AtanDown ^ 2)) * q11EdgeS000G006082F02AtanH1)) = N3.frac (189621812592639324924660816620365434287909377974273113913957833836854286257251078260440348662510726597446762458769577) (((77 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (189621812592639324924660816620365434287909377974273113913957833836854286257251078260440348662510726597446762458769577 : Int) * ((77 * 2 ^ 380 : Nat) : Int) = (189621812592639324924660816620365434287909377974273113913957833836854286257251078260440348662510726597446762458769577 : Int) * ((77 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G006082F02AtanDown ^ 2)) * q11EdgeS000G006082F02AtanH1)) = q11EdgeS000G006082F02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G006082F02AtanDown ^ 2) 0 5 q11EdgeS000G006082F02AtanH1 q11EdgeS000G006082F02AtanH0 q11EdgeS000G006082F02AtanH1_exact hBridge33
theorem q11EdgeS000G006082F02AtanP0_exact : (q11EdgeS000G006082F02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G006082F02AtanP0 := by
  have hBridge1 : q11EdgeS000G006082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G006082F02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_081ea634456ce745 : q11EdgeS000G006082F02AtanP1 = N3.frac (409098771032807025) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS000G006082F02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G006082F02AtanP1_exact : (q11EdgeS000G006082F02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G006082F02AtanP1 := by
  have hBridge1 : q11EdgeS000G006082F02AtanP1 = N3.frac (409098771032807025) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_081ea634456ce745
  have hBridge2 : q11EdgeS000G006082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G006082F02AtanDown = N3.frac (639608295) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (639608295 : Int) * (639608295 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (409098771032807025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G006082F02AtanDown * q11EdgeS000G006082F02AtanDown) = N3.frac (409098771032807025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G006082F02AtanDown ^ 2) = (q11EdgeS000G006082F02AtanDown * q11EdgeS000G006082F02AtanDown) := pow_two q11EdgeS000G006082F02AtanDown
  have hBridge10 : (q11EdgeS000G006082F02AtanDown ^ 2) = N3.frac (409098771032807025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (409098771032807025 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (409098771032807025 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G006082F02AtanP0 * (q11EdgeS000G006082F02AtanDown ^ 2)) = N3.frac (409098771032807025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (409098771032807025 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (409098771032807025 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G006082F02AtanP0 * (q11EdgeS000G006082F02AtanDown ^ 2)) = q11EdgeS000G006082F02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G006082F02AtanDown ^ 2) 0 q11EdgeS000G006082F02AtanP0 q11EdgeS000G006082F02AtanP1 q11EdgeS000G006082F02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_1c227202a22eefe9 : q11EdgeS000G006082F02AtanP2 = N3.frac (167361804460553068216408850889350625) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS000G006082F02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G006082F02AtanP2_exact : (q11EdgeS000G006082F02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G006082F02AtanP2 := by
  have hBridge1 : q11EdgeS000G006082F02AtanP2 = N3.frac (167361804460553068216408850889350625) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_1c227202a22eefe9
  have hBridge2 : q11EdgeS000G006082F02AtanP1 = N3.frac (409098771032807025) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_081ea634456ce745
  have hBridge3 : q11EdgeS000G006082F02AtanDown = N3.frac (639608295) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (639608295 : Int) * (639608295 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (409098771032807025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G006082F02AtanDown * q11EdgeS000G006082F02AtanDown) = N3.frac (409098771032807025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G006082F02AtanDown ^ 2) = (q11EdgeS000G006082F02AtanDown * q11EdgeS000G006082F02AtanDown) := pow_two q11EdgeS000G006082F02AtanDown
  have hBridge10 : (q11EdgeS000G006082F02AtanDown ^ 2) = N3.frac (409098771032807025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (409098771032807025 : Int) * (409098771032807025 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (167361804460553068216408850889350625 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G006082F02AtanP1 * (q11EdgeS000G006082F02AtanDown ^ 2)) = N3.frac (167361804460553068216408850889350625) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (167361804460553068216408850889350625 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (167361804460553068216408850889350625 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G006082F02AtanP1 * (q11EdgeS000G006082F02AtanDown ^ 2)) = q11EdgeS000G006082F02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G006082F02AtanDown ^ 2) 1 q11EdgeS000G006082F02AtanP1 q11EdgeS000G006082F02AtanP2 q11EdgeS000G006082F02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_d4fdb92e31834f5f : q11EdgeS000G006082F02AtanP3 = N3.frac (68467508522645221090594498955158028256930073188140625) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS000G006082F02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G006082F02AtanP3_exact : (q11EdgeS000G006082F02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G006082F02AtanP3 := by
  have hBridge1 : q11EdgeS000G006082F02AtanP3 = N3.frac (68467508522645221090594498955158028256930073188140625) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_d4fdb92e31834f5f
  have hBridge2 : q11EdgeS000G006082F02AtanP2 = N3.frac (167361804460553068216408850889350625) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_1c227202a22eefe9
  have hBridge3 : q11EdgeS000G006082F02AtanDown = N3.frac (639608295) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (639608295 : Int) * (639608295 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (409098771032807025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G006082F02AtanDown * q11EdgeS000G006082F02AtanDown) = N3.frac (409098771032807025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G006082F02AtanDown ^ 2) = (q11EdgeS000G006082F02AtanDown * q11EdgeS000G006082F02AtanDown) := pow_two q11EdgeS000G006082F02AtanDown
  have hBridge10 : (q11EdgeS000G006082F02AtanDown ^ 2) = N3.frac (409098771032807025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (167361804460553068216408850889350625 : Int) * (409098771032807025 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (68467508522645221090594498955158028256930073188140625 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G006082F02AtanP2 * (q11EdgeS000G006082F02AtanDown ^ 2)) = N3.frac (68467508522645221090594498955158028256930073188140625) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (68467508522645221090594498955158028256930073188140625 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (68467508522645221090594498955158028256930073188140625 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G006082F02AtanP2 * (q11EdgeS000G006082F02AtanDown ^ 2)) = q11EdgeS000G006082F02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G006082F02AtanDown ^ 2) 2 q11EdgeS000G006082F02AtanP2 q11EdgeS000G006082F02AtanP3 q11EdgeS000G006082F02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_06a8d3b3ba351632 : q11EdgeS000G006082F02AtanP4 = N3.frac (28009973592292400880975624016365594462777708486184192797007034187890625) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS000G006082F02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G006082F02AtanP4_exact : (q11EdgeS000G006082F02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G006082F02AtanP4 := by
  have hBridge1 : q11EdgeS000G006082F02AtanP4 = N3.frac (28009973592292400880975624016365594462777708486184192797007034187890625) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_06a8d3b3ba351632
  have hBridge2 : q11EdgeS000G006082F02AtanP3 = N3.frac (68467508522645221090594498955158028256930073188140625) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_d4fdb92e31834f5f
  have hBridge3 : q11EdgeS000G006082F02AtanDown = N3.frac (639608295) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (639608295 : Int) * (639608295 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (409098771032807025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G006082F02AtanDown * q11EdgeS000G006082F02AtanDown) = N3.frac (409098771032807025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G006082F02AtanDown ^ 2) = (q11EdgeS000G006082F02AtanDown * q11EdgeS000G006082F02AtanDown) := pow_two q11EdgeS000G006082F02AtanDown
  have hBridge10 : (q11EdgeS000G006082F02AtanDown ^ 2) = N3.frac (409098771032807025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (68467508522645221090594498955158028256930073188140625 : Int) * (409098771032807025 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (28009973592292400880975624016365594462777708486184192797007034187890625 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G006082F02AtanP3 * (q11EdgeS000G006082F02AtanDown ^ 2)) = N3.frac (28009973592292400880975624016365594462777708486184192797007034187890625) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (28009973592292400880975624016365594462777708486184192797007034187890625 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (28009973592292400880975624016365594462777708486184192797007034187890625 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G006082F02AtanP3 * (q11EdgeS000G006082F02AtanDown ^ 2)) = q11EdgeS000G006082F02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G006082F02AtanDown ^ 2) 3 q11EdgeS000G006082F02AtanP3 q11EdgeS000G006082F02AtanP4 q11EdgeS000G006082F02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_200dd1b885cf66ce : q11EdgeS000G006082F02AtanP5 = N3.frac (11458845773268200176938121669065437902902272254574433604631587132317267465699857431640625) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS000G006082F02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G006082F02AtanP5_exact : (q11EdgeS000G006082F02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G006082F02AtanP5 := by
  have hBridge1 : q11EdgeS000G006082F02AtanP5 = N3.frac (11458845773268200176938121669065437902902272254574433604631587132317267465699857431640625) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_200dd1b885cf66ce
  have hBridge2 : q11EdgeS000G006082F02AtanP4 = N3.frac (28009973592292400880975624016365594462777708486184192797007034187890625) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_06a8d3b3ba351632
  have hBridge3 : q11EdgeS000G006082F02AtanDown = N3.frac (639608295) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (639608295 : Int) * (639608295 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (409098771032807025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G006082F02AtanDown * q11EdgeS000G006082F02AtanDown) = N3.frac (409098771032807025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G006082F02AtanDown ^ 2) = (q11EdgeS000G006082F02AtanDown * q11EdgeS000G006082F02AtanDown) := pow_two q11EdgeS000G006082F02AtanDown
  have hBridge10 : (q11EdgeS000G006082F02AtanDown ^ 2) = N3.frac (409098771032807025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (28009973592292400880975624016365594462777708486184192797007034187890625 : Int) * (409098771032807025 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (11458845773268200176938121669065437902902272254574433604631587132317267465699857431640625 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G006082F02AtanP4 * (q11EdgeS000G006082F02AtanDown ^ 2)) = N3.frac (11458845773268200176938121669065437902902272254574433604631587132317267465699857431640625) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11458845773268200176938121669065437902902272254574433604631587132317267465699857431640625 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (11458845773268200176938121669065437902902272254574433604631587132317267465699857431640625 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G006082F02AtanP4 * (q11EdgeS000G006082F02AtanDown ^ 2)) = q11EdgeS000G006082F02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G006082F02AtanDown ^ 2) 4 q11EdgeS000G006082F02AtanP4 q11EdgeS000G006082F02AtanP5 q11EdgeS000G006082F02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_c80ee6dba6b3aaf8 : q11EdgeS000G006082F02AtanP6 = N3.frac (4687799723298495985522122292772952745704208460370262334088512011238397097135707231838298066428144775390625) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS000G006082F02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G006082F02AtanP6_exact : (q11EdgeS000G006082F02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G006082F02AtanP6 := by
  have hBridge1 : q11EdgeS000G006082F02AtanP6 = N3.frac (4687799723298495985522122292772952745704208460370262334088512011238397097135707231838298066428144775390625) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_c80ee6dba6b3aaf8
  have hBridge2 : q11EdgeS000G006082F02AtanP5 = N3.frac (11458845773268200176938121669065437902902272254574433604631587132317267465699857431640625) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_200dd1b885cf66ce
  have hBridge3 : q11EdgeS000G006082F02AtanDown = N3.frac (639608295) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (639608295 : Int) * (639608295 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (409098771032807025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G006082F02AtanDown * q11EdgeS000G006082F02AtanDown) = N3.frac (409098771032807025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G006082F02AtanDown ^ 2) = (q11EdgeS000G006082F02AtanDown * q11EdgeS000G006082F02AtanDown) := pow_two q11EdgeS000G006082F02AtanDown
  have hBridge10 : (q11EdgeS000G006082F02AtanDown ^ 2) = N3.frac (409098771032807025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (11458845773268200176938121669065437902902272254574433604631587132317267465699857431640625 : Int) * (409098771032807025 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (4687799723298495985522122292772952745704208460370262334088512011238397097135707231838298066428144775390625 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G006082F02AtanP5 * (q11EdgeS000G006082F02AtanDown ^ 2)) = N3.frac (4687799723298495985522122292772952745704208460370262334088512011238397097135707231838298066428144775390625) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4687799723298495985522122292772952745704208460370262334088512011238397097135707231838298066428144775390625 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (4687799723298495985522122292772952745704208460370262334088512011238397097135707231838298066428144775390625 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G006082F02AtanP5 * (q11EdgeS000G006082F02AtanDown ^ 2)) = q11EdgeS000G006082F02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G006082F02AtanDown ^ 2) 5 q11EdgeS000G006082F02AtanP5 q11EdgeS000G006082F02AtanP6 q11EdgeS000G006082F02AtanP5_exact hBridge19
def q11EdgeS000G006082F02AtanSeries : QI := ⟨((119131169124835660036302804541755691966760107234461995889426144808585406417943283370214174376805330573492941612086493936786259945774013266120453326245 : Rat) / (1001 * 2 ^ 494)), ((119131169171399856069576564377908034142057831068403854099494456170324475035603298671689171134100609709068388791710455111555559733880623301220768741979 : Rat) / (1001 * 2 ^ 494))⟩
def q11EdgeS000G006082F02AtanShifted : QI := ⟨((119131169124835660036302804541755691966760107234461995889426144808585406417943283370214174376805330573492941612086493936786259945774013266120453326245 : Rat) / (1001 * 2 ^ 494)), ((119131169171399856069576564377908034142057831068403854099494456170324475035603298671689171134100609709068388791710455111555559733880623301220768741979 : Rat) / (1001 * 2 ^ 494))⟩
def q11EdgeS000G006082F02AtanPositive : QI := ⟨((7658224371320384665139824343166272157793747106719091947842680057981134687984800306489454198682727540827613780904425675119989850208618401122209823986200820122654212757 : Rat) / (95462799072265625 * 2 ^ 494)), ((7658224371324825372946341289455266022983649693593449428670084117998596523820516605124185296862950490230940881526464343248428774521950930782744015945729642413897153899 : Rat) / (95462799072265625 * 2 ^ 494))⟩
def q11EdgeS000G006082F02AtanValue : QI := ⟨((1724550397615 : Rat) / 1099511627776), ((1724550397617 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_81376e64028495f0 : q11EdgeS000G006082F02AtanSeries.lo = N3.frac (119131169124835660036302804541755691966760107234461995889426144808585406417943283370214174376805330573492941612086493936786259945774013266120453326245) (((1001 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G006082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b6fbf5688c85e7a4 : q11EdgeS000G006082F02AtanSeries.hi = N3.frac (119131169171399856069576564377908034142057831068403854099494456170324475035603298671689171134100609709068388791710455111555559733880623301220768741979) (((1001 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G006082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G006082F02AtanSeries_exact : atser q11EdgeS000G006082F02AtanRatio = q11EdgeS000G006082F02AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G006082F02AtanRatio q11EdgeS000G006082F02AtanDown q11EdgeS000G006082F02AtanUp q11EdgeS000G006082F02AtanH0 q11EdgeS000G006082F02AtanP6 q11EdgeS000G006082F02AtanSeries
    q11EdgeS000G006082F02AtanDown_exact q11EdgeS000G006082F02AtanUp_exact q11EdgeS000G006082F02AtanH0_exact q11EdgeS000G006082F02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G006082F02AtanDown = N3.frac (639608295) (274877906944) := rfl
  have hBridge5 : q11EdgeS000G006082F02AtanUp = N3.frac (2558433181) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G006082F02AtanH0 = N3.frac (189621812592639324924660816620365434287909377974273113913957833836854286257251078260440348662510726597446762458769577) (((77 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_387a239872131ded
  have hBridge7 : q11EdgeS000G006082F02AtanP6 = N3.frac (4687799723298495985522122292772952745704208460370262334088512011238397097135707231838298066428144775390625) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_c80ee6dba6b3aaf8
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt10 : (0 : Int) * 274877906944 ≤ (639608295 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 639608295 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G006082F02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((77 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt14 : (((77 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt15 : (639608295 : Int) * (189621812592639324924660816620365434287909377974273113913957833836854286257251078260440348662510726597446762458769577 : Int) * (((77 * 2 ^ 418 : Nat) : Int) : Int) = (121283684247187568165013308371859597701824256360635380254847346802283678196442293553071817357234016258204075089523616942841215 : Int) * 274877906944 * ((77 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G006082F02AtanDown * q11EdgeS000G006082F02AtanH0) = N3.frac (121283684247187568165013308371859597701824256360635380254847346802283678196442293553071817357234016258204075089523616942841215) (((77 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (639608295 : Int) * (4687799723298495985522122292772952745704208460370262334088512011238397097135707231838298066428144775390625 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (2998355588320422793364149324461999127795437347661998560209073546595212005831919086175263541969902419800755615234375 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G006082F02AtanDown * q11EdgeS000G006082F02AtanP6) = N3.frac (2998355588320422793364149324461999127795437347661998560209073546595212005831919086175263541969902419800755615234375) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (2998355588320422793364149324461999127795437347661998560209073546595212005831919086175263541969902419800755615234375 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (2998355588320422793364149324461999127795437347661998560209073546595212005831919086175263541969902419800755615234375 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G006082F02AtanDown * q11EdgeS000G006082F02AtanP6) / (13 : Rat)) = N3.frac (2998355588320422793364149324461999127795437347661998560209073546595212005831919086175263541969902419800755615234375) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((77 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((1001 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt32 : ((121283684247187568165013308371859597701824256360635380254847346802283678196442293553071817357234016258204075089523616942841215 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (2998355588320422793364149324461999127795437347661998560209073546595212005831919086175263541969902419800755615234375 : Int) * ((77 * 2 ^ 418 : Nat) : Int)) * (((1001 * 2 ^ 494 : Nat) : Int) : Int) = (119131169124835660036302804541755691966760107234461995889426144808585406417943283370214174376805330573492941612086493936786259945774013266120453326245 : Int) * ((77 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G006082F02AtanDown * q11EdgeS000G006082F02AtanH0) - ((q11EdgeS000G006082F02AtanDown * q11EdgeS000G006082F02AtanP6) / (13 : Rat))) = N3.frac (119131169124835660036302804541755691966760107234461995889426144808585406417943283370214174376805330573492941612086493936786259945774013266120453326245) (((1001 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((77 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((1001 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt37 : ((121283684247187568165013308371859597701824256360635380254847346802283678196442293553071817357234016258204075089523616942841215 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (2998355588320422793364149324461999127795437347661998560209073546595212005831919086175263541969902419800755615234375 : Int) * ((77 * 2 ^ 418 : Nat) : Int)) * (((1001 * 2 ^ 494 : Nat) : Int) : Int) = (119131169124835660036302804541756153713520708579572173968422111956451086915294823317992446574131506236141839727625764927371723310746662582485199419995 : Int) * ((77 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G006082F02AtanDown * q11EdgeS000G006082F02AtanH0) + ((q11EdgeS000G006082F02AtanDown * q11EdgeS000G006082F02AtanP6) / (13 : Rat))) = N3.frac (119131169124835660036302804541756153713520708579572173968422111956451086915294823317992446574131506236141839727625764927371723310746662582485199419995) (((1001 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((2558433181 : Int) * 274877906944 - (639608295 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge43 : (q11EdgeS000G006082F02AtanUp - q11EdgeS000G006082F02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((1001 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((1001 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt47 : ((119131169124835660036302804541756153713520708579572173968422111956451086915294823317992446574131506236141839727625764927371723310746662582485199419995 : Int) * 1099511627776 + (1 : Int) * ((1001 * 2 ^ 494 : Nat) : Int)) * (((1001 * 2 ^ 494 : Nat) : Int) : Int) = (119131169171399856069576564377908034142057831068403854099494456170324475035603298671689171134100609709068388791710455111555559733880623301220768741979 : Int) * ((1001 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G006082F02AtanDown * q11EdgeS000G006082F02AtanH0) + ((q11EdgeS000G006082F02AtanDown * q11EdgeS000G006082F02AtanP6) / (13 : Rat))) + (q11EdgeS000G006082F02AtanUp - q11EdgeS000G006082F02AtanDown)) = N3.frac (119131169171399856069576564377908034142057831068403854099494456170324475035603298671689171134100609709068388791710455111555559733880623301220768741979) (((1001 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G006082F02AtanSeries.lo = N3.frac (119131169124835660036302804541755691966760107234461995889426144808585406417943283370214174376805330573492941612086493936786259945774013266120453326245) (((1001 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_81376e64028495f0
  have hBridge52 : q11EdgeS000G006082F02AtanSeries.hi = N3.frac (119131169171399856069576564377908034142057831068403854099494456170324475035603298671689171134100609709068388791710455111555559733880623301220768741979) (((1001 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_b6fbf5688c85e7a4
  have hInt53 : (((1001 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt54 : (((1001 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt55 : (119131169124835660036302804541755691966760107234461995889426144808585406417943283370214174376805330573492941612086493936786259945774013266120453326245 : Int) * ((1001 * 2 ^ 494 : Nat) : Int) = (119131169124835660036302804541755691966760107234461995889426144808585406417943283370214174376805330573492941612086493936786259945774013266120453326245 : Int) * ((1001 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G006082F02AtanDown * q11EdgeS000G006082F02AtanH0) - ((q11EdgeS000G006082F02AtanDown * q11EdgeS000G006082F02AtanP6) / (13 : Rat))) = q11EdgeS000G006082F02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((1001 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt58 : (((1001 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt59 : (119131169171399856069576564377908034142057831068403854099494456170324475035603298671689171134100609709068388791710455111555559733880623301220768741979 : Int) * ((1001 * 2 ^ 494 : Nat) : Int) = (119131169171399856069576564377908034142057831068403854099494456170324475035603298671689171134100609709068388791710455111555559733880623301220768741979 : Int) * ((1001 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G006082F02AtanDown * q11EdgeS000G006082F02AtanH0) + ((q11EdgeS000G006082F02AtanDown * q11EdgeS000G006082F02AtanP6) / (13 : Rat))) + (q11EdgeS000G006082F02AtanUp - q11EdgeS000G006082F02AtanDown)) = q11EdgeS000G006082F02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_1da3850602199586 : q11EdgeS000G006082F02AtanShifted.lo = N3.frac (119131169124835660036302804541755691966760107234461995889426144808585406417943283370214174376805330573492941612086493936786259945774013266120453326245) (((1001 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G006082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_35a7eefc09baeb6d : q11EdgeS000G006082F02AtanShifted.hi = N3.frac (119131169171399856069576564377908034142057831068403854099494456170324475035603298671689171134100609709068388791710455111555559733880623301220768741979) (((1001 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G006082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G006082F02AtanShifted_exact : atanS q11EdgeS000G006082F02AtanReduced = q11EdgeS000G006082F02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G006082F02AtanReduced q11EdgeS000G006082F02AtanRatio q11EdgeS000G006082F02AtanIndex q11EdgeS000G006082F02AtanSeries q11EdgeS000G006082F02AtanShifted
    q11EdgeS000G006082F02AtanIndex_exact q11EdgeS000G006082F02AtanRatio_exact q11EdgeS000G006082F02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G006082F02AtanSeries.lo = N3.frac (119131169124835660036302804541755691966760107234461995889426144808585406417943283370214174376805330573492941612086493936786259945774013266120453326245) (((1001 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_81376e64028495f0
  have hBridge5 : q11EdgeS000G006082F02AtanSeries.hi = N3.frac (119131169171399856069576564377908034142057831068403854099494456170324475035603298671689171134100609709068388791710455111555559733880623301220768741979) (((1001 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_b6fbf5688c85e7a4
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((1001 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt8 : (((1001 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt9 : ((0 : Int) * ((1001 * 2 ^ 494 : Nat) : Int) + (119131169124835660036302804541755691966760107234461995889426144808585406417943283370214174376805330573492941612086493936786259945774013266120453326245 : Int) * 1) * (((1001 * 2 ^ 494 : Nat) : Int) : Int) = (119131169124835660036302804541755691966760107234461995889426144808585406417943283370214174376805330573492941612086493936786259945774013266120453326245 : Int) * 1 * ((1001 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G006082F02AtanSeries.lo) = N3.frac (119131169124835660036302804541755691966760107234461995889426144808585406417943283370214174376805330573492941612086493936786259945774013266120453326245) (((1001 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1001 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt13 : (((1001 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt14 : ((0 : Int) * ((1001 * 2 ^ 494 : Nat) : Int) + (119131169171399856069576564377908034142057831068403854099494456170324475035603298671689171134100609709068388791710455111555559733880623301220768741979 : Int) * 1) * (((1001 * 2 ^ 494 : Nat) : Int) : Int) = (119131169171399856069576564377908034142057831068403854099494456170324475035603298671689171134100609709068388791710455111555559733880623301220768741979 : Int) * 1 * ((1001 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G006082F02AtanSeries.hi) = N3.frac (119131169171399856069576564377908034142057831068403854099494456170324475035603298671689171134100609709068388791710455111555559733880623301220768741979) (((1001 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G006082F02AtanShifted.lo = N3.frac (119131169124835660036302804541755691966760107234461995889426144808585406417943283370214174376805330573492941612086493936786259945774013266120453326245) (((1001 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_1da3850602199586
  have hBridge17 : q11EdgeS000G006082F02AtanShifted.hi = N3.frac (119131169171399856069576564377908034142057831068403854099494456170324475035603298671689171134100609709068388791710455111555559733880623301220768741979) (((1001 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_35a7eefc09baeb6d
  have hInt18 : (((1001 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt19 : (((1001 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt20 : (119131169124835660036302804541755691966760107234461995889426144808585406417943283370214174376805330573492941612086493936786259945774013266120453326245 : Int) * ((1001 * 2 ^ 494 : Nat) : Int) = (119131169124835660036302804541755691966760107234461995889426144808585406417943283370214174376805330573492941612086493936786259945774013266120453326245 : Int) * ((1001 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G006082F02AtanSeries.lo) = q11EdgeS000G006082F02AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((1001 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt23 : (((1001 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt24 : (119131169171399856069576564377908034142057831068403854099494456170324475035603298671689171134100609709068388791710455111555559733880623301220768741979 : Int) * ((1001 * 2 ^ 494 : Nat) : Int) = (119131169171399856069576564377908034142057831068403854099494456170324475035603298671689171134100609709068388791710455111555559733880623301220768741979 : Int) * ((1001 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G006082F02AtanSeries.hi) = q11EdgeS000G006082F02AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G006082F02AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_5c2c1a2312dedeb0 : q11EdgeS000G006082F02AtanPositive.lo = N3.frac (7658224371320384665139824343166272157793747106719091947842680057981134687984800306489454198682727540827613780904425675119989850208618401122209823986200820122654212757) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G006082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3a07721b9ff7baf7 : q11EdgeS000G006082F02AtanPositive.hi = N3.frac (7658224371324825372946341289455266022983649693593449428670084117998596523820516605124185296862950490230940881526464343248428774521950930782744015945729642413897153899) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G006082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G006082F02AtanPositive_exact : atanP q11EdgeS000G006082F02AtanMagnitude = q11EdgeS000G006082F02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G006082F02AtanMagnitude q11EdgeS000G006082F02AtanReduced q11EdgeS000G006082F02AtanShifted q11EdgeS000G006082F02AtanPositive
    q11EdgeS000G006082F02AtanReduced_exact q11EdgeS000G006082F02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G006082F02AtanMagnitude = N3.frac (24532292021405097572309) (57083734550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (57083734550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 57083734549999999999 rfl
  have hInt7 : (1 : Int) * 57083734550000000000 < (24532292021405097572309 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24475208286855097572308 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G006082F02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G006082F02AtanShifted.lo = N3.frac (119131169124835660036302804541755691966760107234461995889426144808585406417943283370214174376805330573492941612086493936786259945774013266120453326245) (((1001 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_1da3850602199586
  have hBridge24 : q11EdgeS000G006082F02AtanShifted.hi = N3.frac (119131169171399856069576564377908034142057831068403854099494456170324475035603298671689171134100609709068388791710455111555559733880623301220768741979) (((1001 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_35a7eefc09baeb6d
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((1001 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt32 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((1001 * 2 ^ 494 : Nat) : Int) - (119131169171399856069576564377908034142057831068403854099494456170324475035603298671689171134100609709068388791710455111555559733880623301220768741979 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) = (7658224371320384665139824343166272157793747106719091947842680057981134687984800306489454198682727540827613780904425675119989850208618401122209823986200820122654212757 : Int) * 100000000000000000000 * ((1001 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G006082F02AtanShifted.hi) = N3.frac (7658224371320384665139824343166272157793747106719091947842680057981134687984800306489454198682727540827613780904425675119989850208618401122209823986200820122654212757) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((1001 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt42 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((1001 * 2 ^ 494 : Nat) : Int) - (119131169124835660036302804541755691966760107234461995889426144808585406417943283370214174376805330573492941612086493936786259945774013266120453326245 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) = (7658224371324825372946341289455266022983649693593449428670084117998596523820516605124185296862950490230940881526464343248428774521950930782744015945729642413897153899 : Int) * 200000000000000000000 * ((1001 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G006082F02AtanShifted.lo) = N3.frac (7658224371324825372946341289455266022983649693593449428670084117998596523820516605124185296862950490230940881526464343248428774521950930782744015945729642413897153899) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G006082F02AtanPositive.lo = N3.frac (7658224371320384665139824343166272157793747106719091947842680057981134687984800306489454198682727540827613780904425675119989850208618401122209823986200820122654212757) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_5c2c1a2312dedeb0
  have hBridge46 : q11EdgeS000G006082F02AtanPositive.hi = N3.frac (7658224371324825372946341289455266022983649693593449428670084117998596523820516605124185296862950490230940881526464343248428774521950930782744015945729642413897153899) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_3a07721b9ff7baf7
  have hInt47 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (7658224371320384665139824343166272157793747106719091947842680057981134687984800306489454198682727540827613780904425675119989850208618401122209823986200820122654212757 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) = (7658224371320384665139824343166272157793747106719091947842680057981134687984800306489454198682727540827613780904425675119989850208618401122209823986200820122654212757 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G006082F02AtanShifted.hi) = q11EdgeS000G006082F02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (7658224371324825372946341289455266022983649693593449428670084117998596523820516605124185296862950490230940881526464343248428774521950930782744015945729642413897153899 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) = (7658224371324825372946341289455266022983649693593449428670084117998596523820516605124185296862950490230940881526464343248428774521950930782744015945729642413897153899 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G006082F02AtanShifted.lo) = q11EdgeS000G006082F02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G006082F02AtanValue_exact : atanI q11EdgeS000G006082F02AtanArgument = q11EdgeS000G006082F02AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G006082F02AtanArgument q11EdgeS000G006082F02AtanMagnitude q11EdgeS000G006082F02AtanPositive q11EdgeS000G006082F02AtanValue
    q11EdgeS000G006082F02AtanMagnitude_exact q11EdgeS000G006082F02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G006082F02AtanArgument = N3.frac (24532292021405097572309) (57083734550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (57083734550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 57083734549999999999 rfl
  have hInt7 : (0 : Int) * 57083734550000000000 ≤ (24532292021405097572309 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24532292021405097572309 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G006082F02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G006082F02AtanPositive.lo = N3.frac (7658224371320384665139824343166272157793747106719091947842680057981134687984800306489454198682727540827613780904425675119989850208618401122209823986200820122654212757) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_5c2c1a2312dedeb0
  have hBridge10 : q11EdgeS000G006082F02AtanPositive.hi = N3.frac (7658224371324825372946341289455266022983649693593449428670084117998596523820516605124185296862950490230940881526464343248428774521950930782744015945729642413897153899) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_3a07721b9ff7baf7
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1724550397615 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) ≤ (7658224371320384665139824343166272157793747106719091947842680057981134687984800306489454198682727540827613780904425675119989850208618401122209823986200820122654212757 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1192064267564808670862509123014942513061329910666600134063081464674182680491427315459247293228741410220186468288396506515922640470773417208458679085709442032894738432 rfl
  have hInt13 : (7658224371320384665139824343166272157793747106719091947842680057981134687984800306489454198682727540827613780904425675119989850208618401122209823986200820122654212757 : Int) * 1099511627776 < ((1724550397615 : Int)+1) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 3690545574413797928532770294208431662023586871845331306577568717489875304756362349760168971094001500921980341168678539606488958990113416528410799314290557967105261567 rfl
  have hBridge14 : (rdn q11EdgeS000G006082F02AtanPositive.lo) = N3.frac (1724550397615) 1099511627776 := root129_rdn_cert (1724550397615 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1724550397617 : Int)-1) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) < (7658224371324825372946341289455266022983649693593449428670084117998596523820516605124185296862950490230940881526464343248428774521950930782744015945729642413897153899 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1192064294407240146607636934019264991074458866816418031693093386195841526050553858424837537949866854190297792346254569944223787235636690597975712118469607343075098623 rfl
  have hInt17 : (7658224371324825372946341289455266022983649693593449428670084117998596523820516605124185296862950490230940881526464343248428774521950930782744015945729642413897153899 : Int) * 1099511627776 ≤ (1724550397617 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 3690545547571366452787642483204109184010457915695513408947556795968216459197235806794578726372876056951869017110820476178187812225250143138893766281530392656924901376 rfl
  have hBridge18 : (rup q11EdgeS000G006082F02AtanPositive.hi) = N3.frac (1724550397617) 1099511627776 := root129_rup_cert (1724550397617 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G006082F02AtanValue.lo = N3.frac (1724550397615) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G006082F02AtanValue.hi = N3.frac (1724550397617) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1724550397615 : Int) * 1099511627776 = (1724550397615 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G006082F02AtanPositive.lo) = q11EdgeS000G006082F02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1724550397617 : Int) * 1099511627776 = (1724550397617 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G006082F02AtanPositive.hi) = q11EdgeS000G006082F02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G006082F02 : EV := ⟨⟨((1602673644827 : Rat) / 549755813888), ((3205347289761 : Rat) / 1099511627776)⟩, ⟨((1748806483789 : Rat) / 1099511627776), ((3497612967621 : Rat) / 2199023255552)⟩, ⟨((1724550397615 : Rat) / 1099511627776), ((1724550397617 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G006082F02AtU_exact : edge q11EdgeS000G006082F02U q11EdgeS000G006082Y = q11EdgeS000G006082F02 := by
  refine q11Edge082_exact q11EdgeS000G006082F02U q11EdgeS000G006082Y q11EdgeS000G006082F02LogArgument q11EdgeS000G006082F02AtanArgument q11EdgeS000G006082F02LogValue q11EdgeS000G006082F02AtanValue q11EdgeS000G006082F02
    q11EdgeS000G006082F02LogArgument_exact q11EdgeS000G006082F02AtanArgument_exact q11EdgeS000G006082F02LogValue_exact q11EdgeS000G006082F02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G006082F02U = N3.frac (24532292021405097572309) (5000124275004297205000) := rfl
  have hBridge5 : q11EdgeS000G006082Y = N3.frac (11416746910000000) (1000024855000859441) := rfl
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
  have hInt17 : 0 < (5000124275004297205000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5000124275004297204999 rfl
  have hInt18 : (0 : Int) * 5000124275004297205000 ≤ (24532292021405097572309 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24532292021405097572309 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G006082F02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1000024855000859441 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1000024855000859440 rfl
  have hInt22 : (0 : Int) * 1000024855000859441 ≤ (11416746910000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11416746910000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G006082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G006082F02LogValue.lo = N3.frac (1748806483789) (549755813888) := rfl
  have hBridge25 : q11EdgeS000G006082F02LogValue.hi = N3.frac (3497612967621) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1748806483789 : Int) * (1099511627776 : Int) = (1748806483789 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G006082F02LogValue.lo) = N3.frac (1748806483789) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (3497612967621 : Int) * (2199023255552 : Int) = (3497612967621 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G006082F02LogValue.hi) = N3.frac (3497612967621) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G006082F02AtanValue.lo = N3.frac (1724550397615) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G006082F02AtanValue.hi = N3.frac (1724550397617) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1748806483789 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (649294856013 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G006082F02LogValue.lo) - (1 : Rat)) = N3.frac (649294856013) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5000124275004297205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5497694780692266689264437166080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (24532292021405097572309 : Int) * (649294856013 : Int) * (5497694780692266689264437166080000 : Int) = (15928691015707091542156588010944017 : Int) * 5000124275004297205000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS000G006082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G006082F02LogValue.lo) - (1 : Rat))) = N3.frac (15928691015707091542156588010944017) (5497694780692266689264437166080000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1000024855000859441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8590148094831666701975683072 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (11416746910000000 : Int) * (1724550397615 : Int) * (8590148094831666701975683072 : Int) = (153818401743049395466015625 : Int) * 1000024855000859441 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G006082Y * q11EdgeS000G006082F02AtanValue.lo) = N3.frac (153818401743049395466015625) (8590148094831666701975683072) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (5497694780692266689264437166080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8590148094831666701975683072 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (5497694780692266689264437166080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((15928691015707091542156588010944017 : Int) * 8590148094831666701975683072 + (153818401743049395466015625 : Int) * 5497694780692266689264437166080000) * (5497694780692266689264437166080000 : Int) = (16027134792822643155254838010944017 : Int) * 5497694780692266689264437166080000 * 8590148094831666701975683072 := rfl
  have hBridge57 : ((q11EdgeS000G006082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G006082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS000G006082Y * q11EdgeS000G006082F02AtanValue.lo)) = N3.frac (16027134792822643155254838010944017) (5497694780692266689264437166080000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((3497612967621 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1298589712069 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G006082F02LogValue.hi) - (1 : Rat)) = N3.frac (1298589712069) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5000124275004297205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (845799197029579490656067256320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (24532292021405097572309 : Int) * (1298589712069 : Int) * (845799197029579490656067256320000 : Int) = (2450567848651467049325661170576717 : Int) * 5000124275004297205000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G006082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G006082F02LogValue.hi) - (1 : Rat))) = N3.frac (2450567848651467049325661170576717) (845799197029579490656067256320000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1000024855000859441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8590148094831666701975683072 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (11416746910000000 : Int) * (1724550397617 : Int) * (8590148094831666701975683072 : Int) = (153818401743227782136484375 : Int) * 1000024855000859441 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G006082Y * q11EdgeS000G006082F02AtanValue.hi) = N3.frac (153818401743227782136484375) (8590148094831666701975683072) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (845799197029579490656067256320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8590148094831666701975683072 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (10995389561384533378528874332160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((2450567848651467049325661170576717 : Int) * 8590148094831666701975683072 + (153818401743227782136484375 : Int) * 845799197029579490656067256320000) * (10995389561384533378528874332160000 : Int) = (32054269586700403202368295217497321 : Int) * 845799197029579490656067256320000 * 8590148094831666701975683072 := rfl
  have hBridge77 : ((q11EdgeS000G006082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G006082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS000G006082Y * q11EdgeS000G006082F02AtanValue.hi)) = N3.frac (32054269586700403202368295217497321) (10995389561384533378528874332160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (5497694780692266689264437166080000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (3205347289654 : Int) * 5497694780692266689264437166080000 ≤ (16027134792822643155254838010944017 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4889935033520140327941570341896192 rfl
  have hInt80 : (16027134792822643155254838010944017 : Int) * 1099511627776 < ((3205347289654 : Int)+1) * 5497694780692266689264437166080000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 607759747172126361322866824183807 rfl
  have hBridge81 : (rdn ((q11EdgeS000G006082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G006082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS000G006082Y * q11EdgeS000G006082F02AtanValue.lo))) = N3.frac (3205347289654) 1099511627776 := root129_rdn_cert (3205347289654 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (10995389561384533378528874332160000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((3205347289761 : Int)-1) * 10995389561384533378528874332160000 < (32054269586700403202368295217497321 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4381867821703896351909362947588095 rfl
  have hInt84 : (32054269586700403202368295217497321 : Int) * 1099511627776 ≤ (3205347289761 : Int) * 10995389561384533378528874332160000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6613521739680637026619511384571904 rfl
  have hBridge85 : (rup ((q11EdgeS000G006082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G006082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS000G006082Y * q11EdgeS000G006082F02AtanValue.hi))) = N3.frac (3205347289761) 1099511627776 := root129_rup_cert (3205347289761 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G006082F02.g.lo = N3.frac (1602673644827) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (3205347289654 : Int) * 549755813888 = (1602673644827 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G006082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G006082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS000G006082Y * q11EdgeS000G006082F02AtanValue.lo))) = q11EdgeS000G006082F02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G006082F02.g.hi = N3.frac (3205347289761) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3205347289761 : Int) * 1099511627776 = (3205347289761 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G006082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G006082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS000G006082Y * q11EdgeS000G006082F02AtanValue.hi))) = q11EdgeS000G006082F02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G006082F02.l.lo = N3.frac (1748806483789) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1748806483789 : Int) * 1099511627776 = (1748806483789 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G006082F02LogValue.lo) = q11EdgeS000G006082F02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G006082F02.l.hi = N3.frac (3497612967621) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (3497612967621 : Int) * 2199023255552 = (3497612967621 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G006082F02LogValue.hi) = q11EdgeS000G006082F02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G006082F02.a.lo = N3.frac (1724550397615) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1724550397615 : Int) * 1099511627776 = (1724550397615 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G006082F02AtanValue.lo = q11EdgeS000G006082F02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G006082F02.a.hi = N3.frac (1724550397617) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1724550397617 : Int) * 1099511627776 = (1724550397617 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G006082F02AtanValue.hi = q11EdgeS000G006082F02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G006082F02_exact : edge (q11EdgeS000G006082X + frequencyEdge 2) q11EdgeS000G006082Y = q11EdgeS000G006082F02 := by
  rw [q11EdgeS000G006082F02U_exact]
  exact q11EdgeS000G006082F02AtU_exact

end Li2Lean.P0.Q11Data
end
