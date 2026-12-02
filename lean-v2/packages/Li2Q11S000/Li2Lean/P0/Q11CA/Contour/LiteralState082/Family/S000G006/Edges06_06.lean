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
def q11EdgeS000G006082P06U : Rat := ((7031857058890057354809 : Rat) / 5000124275004297205000)
def q11EdgeS000G006082P06LogArgument : Rat := ((49450272249412102413371655878693594115426481 : Rat) / 25001242765487248743070321215970812025000000)
def q11EdgeS000G006082P06AtanArgument : Rat := ((7031857058890057354809 : Rat) / 57083734550000000000)
theorem q11EdgeS000G006082P06U_exact : q11EdgeS000G006082X - pinnedEdge 6 = q11EdgeS000G006082P06U := by
  have hBridge1 : q11EdgeS000G006082X = N3.frac (12031981333894354559809) (5000124275004297205000) := rfl
  have hBridge2 : pinnedEdge 6 = N3.frac (32) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5000124275004297205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5000124275004297205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12031981333894354559809 : Int) * 32 - (32 : Int) * 5000124275004297205000) * (5000124275004297205000 : Int) = (7031857058890057354809 : Int) * 5000124275004297205000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G006082X - pinnedEdge 6) = N3.frac (7031857058890057354809) (5000124275004297205000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G006082P06U = N3.frac (7031857058890057354809) (5000124275004297205000) := rfl
  have hInt9 : (5000124275004297205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5000124275004297205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (7031857058890057354809 : Int) * 5000124275004297205000 = (7031857058890057354809 : Int) * 5000124275004297205000 := rfl
  have hBridge12 : (q11EdgeS000G006082X - pinnedEdge 6) = q11EdgeS000G006082P06U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G006082P06LogArgument_exact : q11EdgeS000G006082P06U ^ 2 + q11EdgeS000G006082Y ^ 2 = q11EdgeS000G006082P06LogArgument := by
  have hBridge1 : q11EdgeS000G006082P06U = N3.frac (7031857058890057354809) (5000124275004297205000) := rfl
  have hInt2 : (5000124275004297205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5000124275004297205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25001242765487248743070321215970812025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (7031857058890057354809 : Int) * (7031857058890057354809 : Int) * (25001242765487248743070321215970812025000000 : Int) = (49447013696661927549669155878693594115426481 : Int) * 5000124275004297205000 * 5000124275004297205000 := rfl
  have hBridge6 : (q11EdgeS000G006082P06U * q11EdgeS000G006082P06U) = N3.frac (49447013696661927549669155878693594115426481) (25001242765487248743070321215970812025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G006082P06U ^ 2) = (q11EdgeS000G006082P06U * q11EdgeS000G006082P06U) := pow_two q11EdgeS000G006082P06U
  have hBridge8 : (q11EdgeS000G006082P06U ^ 2) = N3.frac (49447013696661927549669155878693594115426481) (25001242765487248743070321215970812025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((49447013696661927549669155878693594115426481 : Int) * 1000049710619489949722812848638832481 + (130342110006994548100000000000000 : Int) * 25001242765487248743070321215970812025000000) * (25001242765487248743070321215970812025000000 : Int) = (49450272249412102413371655878693594115426481 : Int) * 25001242765487248743070321215970812025000000 * 1000049710619489949722812848638832481 := rfl
  have hBridge21 : ((q11EdgeS000G006082P06U ^ 2) + (q11EdgeS000G006082Y ^ 2)) = N3.frac (49450272249412102413371655878693594115426481) (25001242765487248743070321215970812025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G006082P06LogArgument = N3.frac (49450272249412102413371655878693594115426481) (25001242765487248743070321215970812025000000) := rfl
  have hInt23 : (25001242765487248743070321215970812025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25001242765487248743070321215970812025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (49450272249412102413371655878693594115426481 : Int) * 25001242765487248743070321215970812025000000 = (49450272249412102413371655878693594115426481 : Int) * 25001242765487248743070321215970812025000000 := rfl
  have hBridge26 : ((q11EdgeS000G006082P06U ^ 2) + (q11EdgeS000G006082Y ^ 2)) = q11EdgeS000G006082P06LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G006082P06AtanArgument_exact : q11EdgeS000G006082P06U / q11EdgeS000G006082Y = q11EdgeS000G006082P06AtanArgument := by
  have hBridge1 : q11EdgeS000G006082P06U = N3.frac (7031857058890057354809) (5000124275004297205000) := rfl
  have hBridge2 : q11EdgeS000G006082Y = N3.frac (11416746910000000) (1000024855000859441) := rfl
  have hInt3 : (5000124275004297205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1000024855000859441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (57083734550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (11416746910000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (7031857058890057354809 : Int) * 1000024855000859441 * (57083734550000000000 : Int) = (7031857058890057354809 : Int) * 5000124275004297205000 * (11416746910000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G006082P06U / q11EdgeS000G006082Y) = N3.frac (7031857058890057354809) (57083734550000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G006082P06AtanArgument = N3.frac (7031857058890057354809) (57083734550000000000) := rfl
  have hInt10 : (57083734550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (57083734550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (7031857058890057354809 : Int) * 57083734550000000000 = (7031857058890057354809 : Int) * 57083734550000000000 := rfl
  have hBridge13 : (q11EdgeS000G006082P06U / q11EdgeS000G006082Y) = q11EdgeS000G006082P06AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G006082P06LogK : Int := 1
def q11EdgeS000G006082P06LogDown : Rat := ((1087368932915 : Rat) / 1099511627776)
def q11EdgeS000G006082P06LogUp : Rat := ((271842233229 : Rat) / 274877906944)
def q11EdgeS000G006082P06LogY : Rat := ((-12142694861 : Rat) / 2186880560691)
theorem q11EdgeS000G006082P06LogK_exact : logRed q11EdgeS000G006082P06LogArgument = q11EdgeS000G006082P06LogK := by
  have hBridge1 : q11EdgeS000G006082P06LogArgument = N3.frac (49450272249412102413371655878693594115426481) (25001242765487248743070321215970812025000000) := rfl
  have hInt2 : (25001242765487248743070321215970812025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-2514349406065558313817112403269312082668079 : Int) * 49450272249412102413371655878693594115426481 + (4973163287375739077900334022370740948364298 : Int) * 25001242765487248743070321215970812025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G006082P06LogArgument.num = (49450272249412102413371655878693594115426481 : Int) ∧ q11EdgeS000G006082P06LogArgument.den = (25001242765487248743070321215970812025000000 : Nat) := N3.canonical hInt2 (-2514349406065558313817112403269312082668079) (4973163287375739077900334022370740948364298) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 145 ≤ 49450272249412102413371655878693594115426481 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (49450272249412102413371655878693594115426481 : Nat) < 2 ^ (145 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 49450272249412102413371655878693594115426481 = 145 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25001242765487248743070321215970812025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25001242765487248743070321215970812025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25001242765487248743070321215970812025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (25001242765487248743070321215970812025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (50002485530974497486140642431941624050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (49450272249412102413371655878693594115426481 : Int) * 1 * (50002485530974497486140642431941624050000000 : Int) = (49450272249412102413371655878693594115426481 : Int) * 25001242765487248743070321215970812025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS000G006082P06LogArgument / pow2z (1 : Int)) = N3.frac (49450272249412102413371655878693594115426481) (50002485530974497486140642431941624050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (50002485530974497486140642431941624050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50002485530974497486140642431941624049999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (49450272249412102413371655878693594115426481 : Int) * 3 ≤ (4 : Int) * 50002485530974497486140642431941624050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 51659125375661682704447602091685713853720557 rfl
  have hBridge42 : (q11EdgeS000G006082P06LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (50002485530974497486140642431941624050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50002485530974497486140642431941624049999999 rfl
  have hInt45 : (2 : Int) * 50002485530974497486140642431941624050000000 ≤ (49450272249412102413371655878693594115426481 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 48345845686287312267833682772197534246279443 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G006082P06LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (145 : Int) - 144 = 1 := rfl
  have he : (Nat.log2 q11EdgeS000G006082P06LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G006082P06LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 49450272249412102413371655878693594115426481 : Int) - (Nat.log2 25001242765487248743070321215970812025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G006082P06LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS000G006082P06LogDown_exact : rdn (q11EdgeS000G006082P06LogArgument / pow2z q11EdgeS000G006082P06LogK) = q11EdgeS000G006082P06LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G006082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G006082P06LogK]
  have hBridge8 : pow2z q11EdgeS000G006082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G006082P06LogArgument = N3.frac (49450272249412102413371655878693594115426481) (25001242765487248743070321215970812025000000) := rfl
  have hInt10 : (25001242765487248743070321215970812025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (50002485530974497486140642431941624050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (49450272249412102413371655878693594115426481 : Int) * 1 * (50002485530974497486140642431941624050000000 : Int) = (49450272249412102413371655878693594115426481 : Int) * 25001242765487248743070321215970812025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G006082P06LogArgument / pow2z q11EdgeS000G006082P06LogK) = N3.frac (49450272249412102413371655878693594115426481) (50002485530974497486140642431941624050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (50002485530974497486140642431941624050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1087368932915 : Int) * 50002485530974497486140642431941624050000000 ≤ (49450272249412102413371655878693594115426481 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3995271977587020809979007375824351015536256 rfl
  have hInt18 : (49450272249412102413371655878693594115426481 : Int) * 1099511627776 < ((1087368932915 : Int)+1) * 50002485530974497486140642431941624050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 46007213553387476676161635056117273034463743 rfl
  have hBridge19 : (rdn (q11EdgeS000G006082P06LogArgument / pow2z q11EdgeS000G006082P06LogK)) = N3.frac (1087368932915) 1099511627776 := root129_rdn_cert (1087368932915 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G006082P06LogDown = N3.frac (1087368932915) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1087368932915 : Int) * 1099511627776 = (1087368932915 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G006082P06LogArgument / pow2z q11EdgeS000G006082P06LogK)) = q11EdgeS000G006082P06LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G006082P06LogUp_exact : rup (q11EdgeS000G006082P06LogArgument / pow2z q11EdgeS000G006082P06LogK) = q11EdgeS000G006082P06LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G006082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G006082P06LogK]
  have hBridge8 : pow2z q11EdgeS000G006082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G006082P06LogArgument = N3.frac (49450272249412102413371655878693594115426481) (25001242765487248743070321215970812025000000) := rfl
  have hInt10 : (25001242765487248743070321215970812025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (50002485530974497486140642431941624050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (49450272249412102413371655878693594115426481 : Int) * 1 * (50002485530974497486140642431941624050000000 : Int) = (49450272249412102413371655878693594115426481 : Int) * 25001242765487248743070321215970812025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G006082P06LogArgument / pow2z q11EdgeS000G006082P06LogK) = N3.frac (49450272249412102413371655878693594115426481) (50002485530974497486140642431941624050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (50002485530974497486140642431941624050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1087368932916 : Int)-1) * 50002485530974497486140642431941624050000000 < (49450272249412102413371655878693594115426481 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3995271977587020809979007375824351015536255 rfl
  have hInt18 : (49450272249412102413371655878693594115426481 : Int) * 1099511627776 ≤ (1087368932916 : Int) * 50002485530974497486140642431941624050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 46007213553387476676161635056117273034463744 rfl
  have hBridge19 : (rup (q11EdgeS000G006082P06LogArgument / pow2z q11EdgeS000G006082P06LogK)) = N3.frac (1087368932916) 1099511627776 := root129_rup_cert (1087368932916 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G006082P06LogUp = N3.frac (271842233229) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1087368932916 : Int) * 274877906944 = (271842233229 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G006082P06LogArgument / pow2z q11EdgeS000G006082P06LogK)) = q11EdgeS000G006082P06LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G006082P06LogY_exact : logCoordinate q11EdgeS000G006082P06LogDown = q11EdgeS000G006082P06LogY := by
  have hBridge1 : q11EdgeS000G006082P06LogDown = N3.frac (1087368932915) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1087368932915 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-12142694861 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS000G006082P06LogDown - (1 : Rat)) = N3.frac (-12142694861) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1087368932915 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2186880560691 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS000G006082P06LogDown + (1 : Rat)) = N3.frac (2186880560691) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2186880560691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2186880560691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-12142694861 : Int) * 1099511627776 * (2186880560691 : Int) = (-12142694861 : Int) * 1099511627776 * (2186880560691 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G006082P06LogDown - (1 : Rat)) / (q11EdgeS000G006082P06LogDown + (1 : Rat))) = N3.frac (-12142694861) (2186880560691) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G006082P06LogDown = ((q11EdgeS000G006082P06LogDown - (1 : Rat)) / (q11EdgeS000G006082P06LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G006082P06LogDown = N3.frac (-12142694861) (2186880560691) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G006082P06LogY = N3.frac (-12142694861) (2186880560691) := rfl
  have hInt23 : (2186880560691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2186880560691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-12142694861 : Int) * 2186880560691 = (-12142694861 : Int) * 2186880560691 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G006082P06LogDown = q11EdgeS000G006082P06LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G006082P06LogH0 : Rat := ((29187835783706036755265491702492174150705063762989348500671121299244160332526961916030213290036499512972590305773210383477484 : Rat) / 29187535823084425280473337121992096375701711703593345434296009121946002087528719573963480515523898845080008871107809168466345)
def q11EdgeS000G006082P06LogH1 : Rat := ((2034389387996924694700715411208459956752583828137303776831236898523689693300166033145217298757157259 : Rat) / 6103055265495920173289443340488546872434651299548330847198366362887164878262568521355502007757903745)
def q11EdgeS000G006082P06LogH2 : Rat := ((255232946486683476595280674410227579538583487683547386623496653878026816864 : Rat) / 1276136628986630519694527919837684046061773832447084055114939311948997749145)
def q11EdgeS000G006082P06LogH3 : Rat := ((7624114605734475316723147323148019239393605040967 : Rat) / 53367522494785434944769532226702964732753964672509)
def q11EdgeS000G006082P06LogH4 : Rat := ((177132119391772370641940 : Rat) / 1594148862242727511465827)
def q11EdgeS000G006082P06LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G006082P06LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G006082P06LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G006082P06LogP1 : Rat := ((147445038487355809321 : Rat) / 4782446586728182534397481)
def q11EdgeS000G006082P06LogP2 : Rat := ((21740039374537835887226883274926910481041 : Rat) / 22871795354908043547758370954301270599751699145361)
def q11EdgeS000G006082P06LogP3 : Rat := ((3205460942295361928878225168248498547900091929167853981583161 : Rat) / 109383139627425473116673821700372918233866328495464347581280512452771235641)
def q11EdgeS000G006082P06LogP4 : Rat := ((472629312006455458606414599578015330363892276554590125882880157056331658020443681 : Rat) / 523119022756793157710523714899018303351541539961285501188431402533185560993934444687614457807820321)
def q11EdgeS000G006082P06LogP5 : Rat := ((69686847099044322201263750084202656329500456952937956061149472543703118058067427503852008917255350601 : Rat) / 2501788784835807881183428896170751117917289574593715322939657924738228750359604534911155472759191329578286474666383643011401)
def q11EdgeS000G006082P06LogP6 : Rat := ((10274979852581069617633103971234547033470202868885019589016913487767301459878939698408365605509344675948458152167958751921 : Rat) / 11964671234752856869786516029108199081782335903196297233188970347904100027850779849987359447403593201425253873129163867858718403548048207877948680881)
theorem q11EdgeS000G006082P06LogH6_exact : hsum (q11EdgeS000G006082P06LogY ^ 2) 6 0 = q11EdgeS000G006082P06LogH6 := by
  have hBridge1 : q11EdgeS000G006082P06LogY = N3.frac (-12142694861) (2186880560691) := rfl
  have hInt2 : (2186880560691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2186880560691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4782446586728182534397481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-12142694861 : Int) * (-12142694861 : Int) * (4782446586728182534397481 : Int) = (147445038487355809321 : Int) * 2186880560691 * 2186880560691 := rfl
  have hBridge6 : (q11EdgeS000G006082P06LogY * q11EdgeS000G006082P06LogY) = N3.frac (147445038487355809321) (4782446586728182534397481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G006082P06LogY ^ 2) = (q11EdgeS000G006082P06LogY * q11EdgeS000G006082P06LogY) := pow_two q11EdgeS000G006082P06LogY
  have hBridge8 : (q11EdgeS000G006082P06LogY ^ 2) = N3.frac (147445038487355809321) (4782446586728182534397481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G006082P06LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G006082P06LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G006082P06LogH5_exact : hsum (q11EdgeS000G006082P06LogY ^ 2) 5 1 = q11EdgeS000G006082P06LogH5 := by
  have hBridge1 : q11EdgeS000G006082P06LogY = N3.frac (-12142694861) (2186880560691) := rfl
  have hInt2 : (2186880560691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2186880560691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4782446586728182534397481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-12142694861 : Int) * (-12142694861 : Int) * (4782446586728182534397481 : Int) = (147445038487355809321 : Int) * 2186880560691 * 2186880560691 := rfl
  have hBridge6 : (q11EdgeS000G006082P06LogY * q11EdgeS000G006082P06LogY) = N3.frac (147445038487355809321) (4782446586728182534397481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G006082P06LogY ^ 2) = (q11EdgeS000G006082P06LogY * q11EdgeS000G006082P06LogY) := pow_two q11EdgeS000G006082P06LogY
  have hBridge8 : (q11EdgeS000G006082P06LogY ^ 2) = N3.frac (147445038487355809321) (4782446586728182534397481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G006082P06LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G006082P06LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4782446586728182534397481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (147445038487355809321 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4782446586728182534397481 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G006082P06LogY ^ 2) * q11EdgeS000G006082P06LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G006082P06LogY ^ 2) * q11EdgeS000G006082P06LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G006082P06LogY ^ 2) * q11EdgeS000G006082P06LogH6)) = q11EdgeS000G006082P06LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G006082P06LogY ^ 2) 5 0 q11EdgeS000G006082P06LogH6 q11EdgeS000G006082P06LogH5 q11EdgeS000G006082P06LogH6_exact hBridge32
theorem q11EdgeS000G006082P06LogH4_exact : hsum (q11EdgeS000G006082P06LogY ^ 2) 4 2 = q11EdgeS000G006082P06LogH4 := by
  have hBridge1 : q11EdgeS000G006082P06LogY = N3.frac (-12142694861) (2186880560691) := rfl
  have hInt2 : (2186880560691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2186880560691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4782446586728182534397481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-12142694861 : Int) * (-12142694861 : Int) * (4782446586728182534397481 : Int) = (147445038487355809321 : Int) * 2186880560691 * 2186880560691 := rfl
  have hBridge6 : (q11EdgeS000G006082P06LogY * q11EdgeS000G006082P06LogY) = N3.frac (147445038487355809321) (4782446586728182534397481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G006082P06LogY ^ 2) = (q11EdgeS000G006082P06LogY * q11EdgeS000G006082P06LogY) := pow_two q11EdgeS000G006082P06LogY
  have hBridge8 : (q11EdgeS000G006082P06LogY ^ 2) = N3.frac (147445038487355809321) (4782446586728182534397481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G006082P06LogH4 = N3.frac (177132119391772370641940) (1594148862242727511465827) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G006082P06LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4782446586728182534397481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4782446586728182534397481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (147445038487355809321 : Int) * (1 : Int) * (4782446586728182534397481 : Int) = (13404094407941437211 : Int) * 4782446586728182534397481 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G006082P06LogY ^ 2) * q11EdgeS000G006082P06LogH5) = N3.frac (13404094407941437211) (4782446586728182534397481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4782446586728182534397481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1594148862242727511465827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4782446586728182534397481 + (13404094407941437211 : Int) * 9) * (1594148862242727511465827 : Int) = (177132119391772370641940 : Int) * 9 * 4782446586728182534397481 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G006082P06LogY ^ 2) * q11EdgeS000G006082P06LogH5)) = N3.frac (177132119391772370641940) (1594148862242727511465827) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1594148862242727511465827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1594148862242727511465827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (177132119391772370641940 : Int) * 1594148862242727511465827 = (177132119391772370641940 : Int) * 1594148862242727511465827 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G006082P06LogY ^ 2) * q11EdgeS000G006082P06LogH5)) = q11EdgeS000G006082P06LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G006082P06LogY ^ 2) 4 1 q11EdgeS000G006082P06LogH5 q11EdgeS000G006082P06LogH4 q11EdgeS000G006082P06LogH5_exact hBridge32
theorem q11EdgeS000G006082P06LogH3_exact : hsum (q11EdgeS000G006082P06LogY ^ 2) 3 3 = q11EdgeS000G006082P06LogH3 := by
  have hBridge1 : q11EdgeS000G006082P06LogY = N3.frac (-12142694861) (2186880560691) := rfl
  have hInt2 : (2186880560691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2186880560691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4782446586728182534397481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-12142694861 : Int) * (-12142694861 : Int) * (4782446586728182534397481 : Int) = (147445038487355809321 : Int) * 2186880560691 * 2186880560691 := rfl
  have hBridge6 : (q11EdgeS000G006082P06LogY * q11EdgeS000G006082P06LogY) = N3.frac (147445038487355809321) (4782446586728182534397481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G006082P06LogY ^ 2) = (q11EdgeS000G006082P06LogY * q11EdgeS000G006082P06LogY) := pow_two q11EdgeS000G006082P06LogY
  have hBridge8 : (q11EdgeS000G006082P06LogY ^ 2) = N3.frac (147445038487355809321) (4782446586728182534397481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G006082P06LogH3 = N3.frac (7624114605734475316723147323148019239393605040967) (53367522494785434944769532226702964732753964672509) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G006082P06LogH4 = N3.frac (177132119391772370641940) (1594148862242727511465827) := rfl
  have hInt19 : (4782446586728182534397481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1594148862242727511465827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7623931784969347849252790318100423533250566381787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (147445038487355809321 : Int) * (177132119391772370641940 : Int) * (7623931784969347849252790318100423533250566381787 : Int) = (26117252161066781479572149656529449005522740 : Int) * 4782446586728182534397481 * 1594148862242727511465827 := rfl
  have hBridge23 : ((q11EdgeS000G006082P06LogY ^ 2) * q11EdgeS000G006082P06LogH4) = N3.frac (26117252161066781479572149656529449005522740) (7623931784969347849252790318100423533250566381787) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7623931784969347849252790318100423533250566381787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (53367522494785434944769532226702964732753964672509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 7623931784969347849252790318100423533250566381787 + (26117252161066781479572149656529449005522740 : Int) * 7) * (53367522494785434944769532226702964732753964672509 : Int) = (7624114605734475316723147323148019239393605040967 : Int) * 7 * 7623931784969347849252790318100423533250566381787 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G006082P06LogY ^ 2) * q11EdgeS000G006082P06LogH4)) = N3.frac (7624114605734475316723147323148019239393605040967) (53367522494785434944769532226702964732753964672509) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (53367522494785434944769532226702964732753964672509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (53367522494785434944769532226702964732753964672509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (7624114605734475316723147323148019239393605040967 : Int) * 53367522494785434944769532226702964732753964672509 = (7624114605734475316723147323148019239393605040967 : Int) * 53367522494785434944769532226702964732753964672509 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G006082P06LogY ^ 2) * q11EdgeS000G006082P06LogH4)) = q11EdgeS000G006082P06LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G006082P06LogY ^ 2) 3 2 q11EdgeS000G006082P06LogH4 q11EdgeS000G006082P06LogH3 q11EdgeS000G006082P06LogH4_exact hBridge32
theorem q11EdgeS000G006082P06LogH2_exact : hsum (q11EdgeS000G006082P06LogY ^ 2) 2 4 = q11EdgeS000G006082P06LogH2 := by
  have hBridge1 : q11EdgeS000G006082P06LogY = N3.frac (-12142694861) (2186880560691) := rfl
  have hInt2 : (2186880560691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2186880560691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4782446586728182534397481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-12142694861 : Int) * (-12142694861 : Int) * (4782446586728182534397481 : Int) = (147445038487355809321 : Int) * 2186880560691 * 2186880560691 := rfl
  have hBridge6 : (q11EdgeS000G006082P06LogY * q11EdgeS000G006082P06LogY) = N3.frac (147445038487355809321) (4782446586728182534397481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G006082P06LogY ^ 2) = (q11EdgeS000G006082P06LogY * q11EdgeS000G006082P06LogY) := pow_two q11EdgeS000G006082P06LogY
  have hBridge8 : (q11EdgeS000G006082P06LogY ^ 2) = N3.frac (147445038487355809321) (4782446586728182534397481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G006082P06LogH2 = N3.frac (255232946486683476595280674410227579538583487683547386623496653878026816864) (1276136628986630519694527919837684046061773832447084055114939311948997749145) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G006082P06LogH3 = N3.frac (7624114605734475316723147323148019239393605040967) (53367522494785434944769532226702964732753964672509) := rfl
  have hInt19 : (4782446586728182534397481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (53367522494785434944769532226702964732753964672509 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (255227325797326103938905583967536809212354766489416811022987862389799549829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (147445038487355809321 : Int) * (7624114605734475316723147323148019239393605040967 : Int) * (255227325797326103938905583967536809212354766489416811022987862389799549829 : Int) = (1124137871474531275018088538154065245744238826115120101758297645453407 : Int) * 4782446586728182534397481 * 53367522494785434944769532226702964732753964672509 := rfl
  have hBridge23 : ((q11EdgeS000G006082P06LogY ^ 2) * q11EdgeS000G006082P06LogH3) = N3.frac (1124137871474531275018088538154065245744238826115120101758297645453407) (255227325797326103938905583967536809212354766489416811022987862389799549829) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (255227325797326103938905583967536809212354766489416811022987862389799549829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1276136628986630519694527919837684046061773832447084055114939311948997749145 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 255227325797326103938905583967536809212354766489416811022987862389799549829 + (1124137871474531275018088538154065245744238826115120101758297645453407 : Int) * 5) * (1276136628986630519694527919837684046061773832447084055114939311948997749145 : Int) = (255232946486683476595280674410227579538583487683547386623496653878026816864 : Int) * 5 * 255227325797326103938905583967536809212354766489416811022987862389799549829 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G006082P06LogY ^ 2) * q11EdgeS000G006082P06LogH3)) = N3.frac (255232946486683476595280674410227579538583487683547386623496653878026816864) (1276136628986630519694527919837684046061773832447084055114939311948997749145) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1276136628986630519694527919837684046061773832447084055114939311948997749145 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1276136628986630519694527919837684046061773832447084055114939311948997749145 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (255232946486683476595280674410227579538583487683547386623496653878026816864 : Int) * 1276136628986630519694527919837684046061773832447084055114939311948997749145 = (255232946486683476595280674410227579538583487683547386623496653878026816864 : Int) * 1276136628986630519694527919837684046061773832447084055114939311948997749145 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G006082P06LogY ^ 2) * q11EdgeS000G006082P06LogH3)) = q11EdgeS000G006082P06LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G006082P06LogY ^ 2) 2 3 q11EdgeS000G006082P06LogH3 q11EdgeS000G006082P06LogH2 q11EdgeS000G006082P06LogH3_exact hBridge32
theorem q11EdgeS000G006082P06LogH1_exact : hsum (q11EdgeS000G006082P06LogY ^ 2) 1 5 = q11EdgeS000G006082P06LogH1 := by
  have hBridge1 : q11EdgeS000G006082P06LogY = N3.frac (-12142694861) (2186880560691) := rfl
  have hInt2 : (2186880560691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2186880560691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4782446586728182534397481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-12142694861 : Int) * (-12142694861 : Int) * (4782446586728182534397481 : Int) = (147445038487355809321 : Int) * 2186880560691 * 2186880560691 := rfl
  have hBridge6 : (q11EdgeS000G006082P06LogY * q11EdgeS000G006082P06LogY) = N3.frac (147445038487355809321) (4782446586728182534397481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G006082P06LogY ^ 2) = (q11EdgeS000G006082P06LogY * q11EdgeS000G006082P06LogY) := pow_two q11EdgeS000G006082P06LogY
  have hBridge8 : (q11EdgeS000G006082P06LogY ^ 2) = N3.frac (147445038487355809321) (4782446586728182534397481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G006082P06LogH1 = N3.frac (2034389387996924694700715411208459956752583828137303776831236898523689693300166033145217298757157259) (6103055265495920173289443340488546872434651299548330847198366362887164878262568521355502007757903745) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G006082P06LogH2 = N3.frac (255232946486683476595280674410227579538583487683547386623496653878026816864) (1276136628986630519694527919837684046061773832447084055114939311948997749145) := rfl
  have hInt19 : (4782446586728182534397481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1276136628986630519694527919837684046061773832447084055114939311948997749145 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (6103055265495920173289443340488546872434651299548330847198366362887164878262568521355502007757903745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (147445038487355809321 : Int) * (255232946486683476595280674410227579538583487683547386623496653878026816864 : Int) * (6103055265495920173289443340488546872434651299548330847198366362887164878262568521355502007757903745 : Int) = (37632831617970270900964378944332607700061621193494431781444227968067212643192693383296171189344 : Int) * 4782446586728182534397481 * 1276136628986630519694527919837684046061773832447084055114939311948997749145 := rfl
  have hBridge23 : ((q11EdgeS000G006082P06LogY ^ 2) * q11EdgeS000G006082P06LogH2) = N3.frac (37632831617970270900964378944332607700061621193494431781444227968067212643192693383296171189344) (6103055265495920173289443340488546872434651299548330847198366362887164878262568521355502007757903745) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6103055265495920173289443340488546872434651299548330847198366362887164878262568521355502007757903745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (6103055265495920173289443340488546872434651299548330847198366362887164878262568521355502007757903745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 6103055265495920173289443340488546872434651299548330847198366362887164878262568521355502007757903745 + (37632831617970270900964378944332607700061621193494431781444227968067212643192693383296171189344 : Int) * 3) * (6103055265495920173289443340488546872434651299548330847198366362887164878262568521355502007757903745 : Int) = (2034389387996924694700715411208459956752583828137303776831236898523689693300166033145217298757157259 : Int) * 3 * 6103055265495920173289443340488546872434651299548330847198366362887164878262568521355502007757903745 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G006082P06LogY ^ 2) * q11EdgeS000G006082P06LogH2)) = N3.frac (2034389387996924694700715411208459956752583828137303776831236898523689693300166033145217298757157259) (6103055265495920173289443340488546872434651299548330847198366362887164878262568521355502007757903745) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6103055265495920173289443340488546872434651299548330847198366362887164878262568521355502007757903745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6103055265495920173289443340488546872434651299548330847198366362887164878262568521355502007757903745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2034389387996924694700715411208459956752583828137303776831236898523689693300166033145217298757157259 : Int) * 6103055265495920173289443340488546872434651299548330847198366362887164878262568521355502007757903745 = (2034389387996924694700715411208459956752583828137303776831236898523689693300166033145217298757157259 : Int) * 6103055265495920173289443340488546872434651299548330847198366362887164878262568521355502007757903745 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G006082P06LogY ^ 2) * q11EdgeS000G006082P06LogH2)) = q11EdgeS000G006082P06LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G006082P06LogY ^ 2) 1 4 q11EdgeS000G006082P06LogH2 q11EdgeS000G006082P06LogH1 q11EdgeS000G006082P06LogH2_exact hBridge32
theorem q11EdgeS000G006082P06LogH0_exact : hsum (q11EdgeS000G006082P06LogY ^ 2) 0 6 = q11EdgeS000G006082P06LogH0 := by
  have hBridge1 : q11EdgeS000G006082P06LogY = N3.frac (-12142694861) (2186880560691) := rfl
  have hInt2 : (2186880560691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2186880560691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4782446586728182534397481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-12142694861 : Int) * (-12142694861 : Int) * (4782446586728182534397481 : Int) = (147445038487355809321 : Int) * 2186880560691 * 2186880560691 := rfl
  have hBridge6 : (q11EdgeS000G006082P06LogY * q11EdgeS000G006082P06LogY) = N3.frac (147445038487355809321) (4782446586728182534397481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G006082P06LogY ^ 2) = (q11EdgeS000G006082P06LogY * q11EdgeS000G006082P06LogY) := pow_two q11EdgeS000G006082P06LogY
  have hBridge8 : (q11EdgeS000G006082P06LogY ^ 2) = N3.frac (147445038487355809321) (4782446586728182534397481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G006082P06LogH0 = N3.frac (29187835783706036755265491702492174150705063762989348500671121299244160332526961916030213290036499512972590305773210383477484) (29187535823084425280473337121992096375701711703593345434296009121946002087528719573963480515523898845080008871107809168466345) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G006082P06LogH1 = N3.frac (2034389387996924694700715411208459956752583828137303776831236898523689693300166033145217298757157259) (6103055265495920173289443340488546872434651299548330847198366362887164878262568521355502007757903745) := rfl
  have hInt19 : (4782446586728182534397481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6103055265495920173289443340488546872434651299548330847198366362887164878262568521355502007757903745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (29187535823084425280473337121992096375701711703593345434296009121946002087528719573963480515523898845080008871107809168466345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (147445038487355809321 : Int) * (2034389387996924694700715411208459956752583828137303776831236898523689693300166033145217298757157259 : Int) * (29187535823084425280473337121992096375701711703593345434296009121946002087528719573963480515523898845080008871107809168466345 : Int) = (299960621611474792154580500077775003352059396003066375112177298158244998242342066732774512600667892581434665401215011139 : Int) * 4782446586728182534397481 * 6103055265495920173289443340488546872434651299548330847198366362887164878262568521355502007757903745 := rfl
  have hBridge23 : ((q11EdgeS000G006082P06LogY ^ 2) * q11EdgeS000G006082P06LogH1) = N3.frac (299960621611474792154580500077775003352059396003066375112177298158244998242342066732774512600667892581434665401215011139) (29187535823084425280473337121992096375701711703593345434296009121946002087528719573963480515523898845080008871107809168466345) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (29187535823084425280473337121992096375701711703593345434296009121946002087528719573963480515523898845080008871107809168466345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (29187535823084425280473337121992096375701711703593345434296009121946002087528719573963480515523898845080008871107809168466345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 29187535823084425280473337121992096375701711703593345434296009121946002087528719573963480515523898845080008871107809168466345 + (299960621611474792154580500077775003352059396003066375112177298158244998242342066732774512600667892581434665401215011139 : Int) * 1) * (29187535823084425280473337121992096375701711703593345434296009121946002087528719573963480515523898845080008871107809168466345 : Int) = (29187835783706036755265491702492174150705063762989348500671121299244160332526961916030213290036499512972590305773210383477484 : Int) * 1 * 29187535823084425280473337121992096375701711703593345434296009121946002087528719573963480515523898845080008871107809168466345 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G006082P06LogY ^ 2) * q11EdgeS000G006082P06LogH1)) = N3.frac (29187835783706036755265491702492174150705063762989348500671121299244160332526961916030213290036499512972590305773210383477484) (29187535823084425280473337121992096375701711703593345434296009121946002087528719573963480515523898845080008871107809168466345) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (29187535823084425280473337121992096375701711703593345434296009121946002087528719573963480515523898845080008871107809168466345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (29187535823084425280473337121992096375701711703593345434296009121946002087528719573963480515523898845080008871107809168466345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (29187835783706036755265491702492174150705063762989348500671121299244160332526961916030213290036499512972590305773210383477484 : Int) * 29187535823084425280473337121992096375701711703593345434296009121946002087528719573963480515523898845080008871107809168466345 = (29187835783706036755265491702492174150705063762989348500671121299244160332526961916030213290036499512972590305773210383477484 : Int) * 29187535823084425280473337121992096375701711703593345434296009121946002087528719573963480515523898845080008871107809168466345 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G006082P06LogY ^ 2) * q11EdgeS000G006082P06LogH1)) = q11EdgeS000G006082P06LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G006082P06LogY ^ 2) 0 5 q11EdgeS000G006082P06LogH1 q11EdgeS000G006082P06LogH0 q11EdgeS000G006082P06LogH1_exact hBridge32
theorem q11EdgeS000G006082P06LogP0_exact : (q11EdgeS000G006082P06LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G006082P06LogP0 := by
  have hBridge1 : q11EdgeS000G006082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G006082P06LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G006082P06LogP1_exact : (q11EdgeS000G006082P06LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G006082P06LogP1 := by
  have hBridge1 : q11EdgeS000G006082P06LogP1 = N3.frac (147445038487355809321) (4782446586728182534397481) := rfl
  have hBridge2 : q11EdgeS000G006082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G006082P06LogY = N3.frac (-12142694861) (2186880560691) := rfl
  have hInt4 : (2186880560691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2186880560691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4782446586728182534397481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-12142694861 : Int) * (-12142694861 : Int) * (4782446586728182534397481 : Int) = (147445038487355809321 : Int) * 2186880560691 * 2186880560691 := rfl
  have hBridge8 : (q11EdgeS000G006082P06LogY * q11EdgeS000G006082P06LogY) = N3.frac (147445038487355809321) (4782446586728182534397481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G006082P06LogY ^ 2) = (q11EdgeS000G006082P06LogY * q11EdgeS000G006082P06LogY) := pow_two q11EdgeS000G006082P06LogY
  have hBridge10 : (q11EdgeS000G006082P06LogY ^ 2) = N3.frac (147445038487355809321) (4782446586728182534397481) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4782446586728182534397481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4782446586728182534397481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (147445038487355809321 : Int) * (4782446586728182534397481 : Int) = (147445038487355809321 : Int) * 1 * 4782446586728182534397481 := rfl
  have hBridge15 : (q11EdgeS000G006082P06LogP0 * (q11EdgeS000G006082P06LogY ^ 2)) = N3.frac (147445038487355809321) (4782446586728182534397481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4782446586728182534397481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4782446586728182534397481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (147445038487355809321 : Int) * 4782446586728182534397481 = (147445038487355809321 : Int) * 4782446586728182534397481 := rfl
  have hBridge19 : (q11EdgeS000G006082P06LogP0 * (q11EdgeS000G006082P06LogY ^ 2)) = q11EdgeS000G006082P06LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G006082P06LogY ^ 2) 0 q11EdgeS000G006082P06LogP0 q11EdgeS000G006082P06LogP1 q11EdgeS000G006082P06LogP0_exact hBridge19
theorem q11EdgeS000G006082P06LogP2_exact : (q11EdgeS000G006082P06LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G006082P06LogP2 := by
  have hBridge1 : q11EdgeS000G006082P06LogP2 = N3.frac (21740039374537835887226883274926910481041) (22871795354908043547758370954301270599751699145361) := rfl
  have hBridge2 : q11EdgeS000G006082P06LogP1 = N3.frac (147445038487355809321) (4782446586728182534397481) := rfl
  have hBridge3 : q11EdgeS000G006082P06LogY = N3.frac (-12142694861) (2186880560691) := rfl
  have hInt4 : (2186880560691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2186880560691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4782446586728182534397481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-12142694861 : Int) * (-12142694861 : Int) * (4782446586728182534397481 : Int) = (147445038487355809321 : Int) * 2186880560691 * 2186880560691 := rfl
  have hBridge8 : (q11EdgeS000G006082P06LogY * q11EdgeS000G006082P06LogY) = N3.frac (147445038487355809321) (4782446586728182534397481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G006082P06LogY ^ 2) = (q11EdgeS000G006082P06LogY * q11EdgeS000G006082P06LogY) := pow_two q11EdgeS000G006082P06LogY
  have hBridge10 : (q11EdgeS000G006082P06LogY ^ 2) = N3.frac (147445038487355809321) (4782446586728182534397481) := hBridge9.trans hBridge8
  have hInt11 : (4782446586728182534397481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4782446586728182534397481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (22871795354908043547758370954301270599751699145361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (147445038487355809321 : Int) * (147445038487355809321 : Int) * (22871795354908043547758370954301270599751699145361 : Int) = (21740039374537835887226883274926910481041 : Int) * 4782446586728182534397481 * 4782446586728182534397481 := rfl
  have hBridge15 : (q11EdgeS000G006082P06LogP1 * (q11EdgeS000G006082P06LogY ^ 2)) = N3.frac (21740039374537835887226883274926910481041) (22871795354908043547758370954301270599751699145361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (22871795354908043547758370954301270599751699145361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (22871795354908043547758370954301270599751699145361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (21740039374537835887226883274926910481041 : Int) * 22871795354908043547758370954301270599751699145361 = (21740039374537835887226883274926910481041 : Int) * 22871795354908043547758370954301270599751699145361 := rfl
  have hBridge19 : (q11EdgeS000G006082P06LogP1 * (q11EdgeS000G006082P06LogY ^ 2)) = q11EdgeS000G006082P06LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G006082P06LogY ^ 2) 1 q11EdgeS000G006082P06LogP1 q11EdgeS000G006082P06LogP2 q11EdgeS000G006082P06LogP1_exact hBridge19
theorem q11EdgeS000G006082P06LogP3_exact : (q11EdgeS000G006082P06LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G006082P06LogP3 := by
  have hBridge1 : q11EdgeS000G006082P06LogP3 = N3.frac (3205460942295361928878225168248498547900091929167853981583161) (109383139627425473116673821700372918233866328495464347581280512452771235641) := rfl
  have hBridge2 : q11EdgeS000G006082P06LogP2 = N3.frac (21740039374537835887226883274926910481041) (22871795354908043547758370954301270599751699145361) := rfl
  have hBridge3 : q11EdgeS000G006082P06LogY = N3.frac (-12142694861) (2186880560691) := rfl
  have hInt4 : (2186880560691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2186880560691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4782446586728182534397481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-12142694861 : Int) * (-12142694861 : Int) * (4782446586728182534397481 : Int) = (147445038487355809321 : Int) * 2186880560691 * 2186880560691 := rfl
  have hBridge8 : (q11EdgeS000G006082P06LogY * q11EdgeS000G006082P06LogY) = N3.frac (147445038487355809321) (4782446586728182534397481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G006082P06LogY ^ 2) = (q11EdgeS000G006082P06LogY * q11EdgeS000G006082P06LogY) := pow_two q11EdgeS000G006082P06LogY
  have hBridge10 : (q11EdgeS000G006082P06LogY ^ 2) = N3.frac (147445038487355809321) (4782446586728182534397481) := hBridge9.trans hBridge8
  have hInt11 : (22871795354908043547758370954301270599751699145361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4782446586728182534397481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (109383139627425473116673821700372918233866328495464347581280512452771235641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (21740039374537835887226883274926910481041 : Int) * (147445038487355809321 : Int) * (109383139627425473116673821700372918233866328495464347581280512452771235641 : Int) = (3205460942295361928878225168248498547900091929167853981583161 : Int) * 22871795354908043547758370954301270599751699145361 * 4782446586728182534397481 := rfl
  have hBridge15 : (q11EdgeS000G006082P06LogP2 * (q11EdgeS000G006082P06LogY ^ 2)) = N3.frac (3205460942295361928878225168248498547900091929167853981583161) (109383139627425473116673821700372918233866328495464347581280512452771235641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (109383139627425473116673821700372918233866328495464347581280512452771235641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (109383139627425473116673821700372918233866328495464347581280512452771235641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3205460942295361928878225168248498547900091929167853981583161 : Int) * 109383139627425473116673821700372918233866328495464347581280512452771235641 = (3205460942295361928878225168248498547900091929167853981583161 : Int) * 109383139627425473116673821700372918233866328495464347581280512452771235641 := rfl
  have hBridge19 : (q11EdgeS000G006082P06LogP2 * (q11EdgeS000G006082P06LogY ^ 2)) = q11EdgeS000G006082P06LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G006082P06LogY ^ 2) 2 q11EdgeS000G006082P06LogP2 q11EdgeS000G006082P06LogP3 q11EdgeS000G006082P06LogP2_exact hBridge19
theorem q11EdgeS000G006082P06LogP4_exact : (q11EdgeS000G006082P06LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G006082P06LogP4 := by
  have hBridge1 : q11EdgeS000G006082P06LogP4 = N3.frac (472629312006455458606414599578015330363892276554590125882880157056331658020443681) (523119022756793157710523714899018303351541539961285501188431402533185560993934444687614457807820321) := rfl
  have hBridge2 : q11EdgeS000G006082P06LogP3 = N3.frac (3205460942295361928878225168248498547900091929167853981583161) (109383139627425473116673821700372918233866328495464347581280512452771235641) := rfl
  have hBridge3 : q11EdgeS000G006082P06LogY = N3.frac (-12142694861) (2186880560691) := rfl
  have hInt4 : (2186880560691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2186880560691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4782446586728182534397481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-12142694861 : Int) * (-12142694861 : Int) * (4782446586728182534397481 : Int) = (147445038487355809321 : Int) * 2186880560691 * 2186880560691 := rfl
  have hBridge8 : (q11EdgeS000G006082P06LogY * q11EdgeS000G006082P06LogY) = N3.frac (147445038487355809321) (4782446586728182534397481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G006082P06LogY ^ 2) = (q11EdgeS000G006082P06LogY * q11EdgeS000G006082P06LogY) := pow_two q11EdgeS000G006082P06LogY
  have hBridge10 : (q11EdgeS000G006082P06LogY ^ 2) = N3.frac (147445038487355809321) (4782446586728182534397481) := hBridge9.trans hBridge8
  have hInt11 : (109383139627425473116673821700372918233866328495464347581280512452771235641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4782446586728182534397481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (523119022756793157710523714899018303351541539961285501188431402533185560993934444687614457807820321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3205460942295361928878225168248498547900091929167853981583161 : Int) * (147445038487355809321 : Int) * (523119022756793157710523714899018303351541539961285501188431402533185560993934444687614457807820321 : Int) = (472629312006455458606414599578015330363892276554590125882880157056331658020443681 : Int) * 109383139627425473116673821700372918233866328495464347581280512452771235641 * 4782446586728182534397481 := rfl
  have hBridge15 : (q11EdgeS000G006082P06LogP3 * (q11EdgeS000G006082P06LogY ^ 2)) = N3.frac (472629312006455458606414599578015330363892276554590125882880157056331658020443681) (523119022756793157710523714899018303351541539961285501188431402533185560993934444687614457807820321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (523119022756793157710523714899018303351541539961285501188431402533185560993934444687614457807820321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (523119022756793157710523714899018303351541539961285501188431402533185560993934444687614457807820321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (472629312006455458606414599578015330363892276554590125882880157056331658020443681 : Int) * 523119022756793157710523714899018303351541539961285501188431402533185560993934444687614457807820321 = (472629312006455458606414599578015330363892276554590125882880157056331658020443681 : Int) * 523119022756793157710523714899018303351541539961285501188431402533185560993934444687614457807820321 := rfl
  have hBridge19 : (q11EdgeS000G006082P06LogP3 * (q11EdgeS000G006082P06LogY ^ 2)) = q11EdgeS000G006082P06LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G006082P06LogY ^ 2) 3 q11EdgeS000G006082P06LogP3 q11EdgeS000G006082P06LogP4 q11EdgeS000G006082P06LogP3_exact hBridge19
theorem q11EdgeS000G006082P06LogP5_exact : (q11EdgeS000G006082P06LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G006082P06LogP5 := by
  have hBridge1 : q11EdgeS000G006082P06LogP5 = N3.frac (69686847099044322201263750084202656329500456952937956061149472543703118058067427503852008917255350601) (2501788784835807881183428896170751117917289574593715322939657924738228750359604534911155472759191329578286474666383643011401) := rfl
  have hBridge2 : q11EdgeS000G006082P06LogP4 = N3.frac (472629312006455458606414599578015330363892276554590125882880157056331658020443681) (523119022756793157710523714899018303351541539961285501188431402533185560993934444687614457807820321) := rfl
  have hBridge3 : q11EdgeS000G006082P06LogY = N3.frac (-12142694861) (2186880560691) := rfl
  have hInt4 : (2186880560691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2186880560691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4782446586728182534397481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-12142694861 : Int) * (-12142694861 : Int) * (4782446586728182534397481 : Int) = (147445038487355809321 : Int) * 2186880560691 * 2186880560691 := rfl
  have hBridge8 : (q11EdgeS000G006082P06LogY * q11EdgeS000G006082P06LogY) = N3.frac (147445038487355809321) (4782446586728182534397481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G006082P06LogY ^ 2) = (q11EdgeS000G006082P06LogY * q11EdgeS000G006082P06LogY) := pow_two q11EdgeS000G006082P06LogY
  have hBridge10 : (q11EdgeS000G006082P06LogY ^ 2) = N3.frac (147445038487355809321) (4782446586728182534397481) := hBridge9.trans hBridge8
  have hInt11 : (523119022756793157710523714899018303351541539961285501188431402533185560993934444687614457807820321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4782446586728182534397481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2501788784835807881183428896170751117917289574593715322939657924738228750359604534911155472759191329578286474666383643011401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (472629312006455458606414599578015330363892276554590125882880157056331658020443681 : Int) * (147445038487355809321 : Int) * (2501788784835807881183428896170751117917289574593715322939657924738228750359604534911155472759191329578286474666383643011401 : Int) = (69686847099044322201263750084202656329500456952937956061149472543703118058067427503852008917255350601 : Int) * 523119022756793157710523714899018303351541539961285501188431402533185560993934444687614457807820321 * 4782446586728182534397481 := rfl
  have hBridge15 : (q11EdgeS000G006082P06LogP4 * (q11EdgeS000G006082P06LogY ^ 2)) = N3.frac (69686847099044322201263750084202656329500456952937956061149472543703118058067427503852008917255350601) (2501788784835807881183428896170751117917289574593715322939657924738228750359604534911155472759191329578286474666383643011401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2501788784835807881183428896170751117917289574593715322939657924738228750359604534911155472759191329578286474666383643011401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2501788784835807881183428896170751117917289574593715322939657924738228750359604534911155472759191329578286474666383643011401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (69686847099044322201263750084202656329500456952937956061149472543703118058067427503852008917255350601 : Int) * 2501788784835807881183428896170751117917289574593715322939657924738228750359604534911155472759191329578286474666383643011401 = (69686847099044322201263750084202656329500456952937956061149472543703118058067427503852008917255350601 : Int) * 2501788784835807881183428896170751117917289574593715322939657924738228750359604534911155472759191329578286474666383643011401 := rfl
  have hBridge19 : (q11EdgeS000G006082P06LogP4 * (q11EdgeS000G006082P06LogY ^ 2)) = q11EdgeS000G006082P06LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G006082P06LogY ^ 2) 4 q11EdgeS000G006082P06LogP4 q11EdgeS000G006082P06LogP5 q11EdgeS000G006082P06LogP4_exact hBridge19
theorem q11EdgeS000G006082P06LogP6_exact : (q11EdgeS000G006082P06LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G006082P06LogP6 := by
  have hBridge1 : q11EdgeS000G006082P06LogP6 = N3.frac (10274979852581069617633103971234547033470202868885019589016913487767301459878939698408365605509344675948458152167958751921) (11964671234752856869786516029108199081782335903196297233188970347904100027850779849987359447403593201425253873129163867858718403548048207877948680881) := rfl
  have hBridge2 : q11EdgeS000G006082P06LogP5 = N3.frac (69686847099044322201263750084202656329500456952937956061149472543703118058067427503852008917255350601) (2501788784835807881183428896170751117917289574593715322939657924738228750359604534911155472759191329578286474666383643011401) := rfl
  have hBridge3 : q11EdgeS000G006082P06LogY = N3.frac (-12142694861) (2186880560691) := rfl
  have hInt4 : (2186880560691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2186880560691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4782446586728182534397481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-12142694861 : Int) * (-12142694861 : Int) * (4782446586728182534397481 : Int) = (147445038487355809321 : Int) * 2186880560691 * 2186880560691 := rfl
  have hBridge8 : (q11EdgeS000G006082P06LogY * q11EdgeS000G006082P06LogY) = N3.frac (147445038487355809321) (4782446586728182534397481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G006082P06LogY ^ 2) = (q11EdgeS000G006082P06LogY * q11EdgeS000G006082P06LogY) := pow_two q11EdgeS000G006082P06LogY
  have hBridge10 : (q11EdgeS000G006082P06LogY ^ 2) = N3.frac (147445038487355809321) (4782446586728182534397481) := hBridge9.trans hBridge8
  have hInt11 : (2501788784835807881183428896170751117917289574593715322939657924738228750359604534911155472759191329578286474666383643011401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4782446586728182534397481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11964671234752856869786516029108199081782335903196297233188970347904100027850779849987359447403593201425253873129163867858718403548048207877948680881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (69686847099044322201263750084202656329500456952937956061149472543703118058067427503852008917255350601 : Int) * (147445038487355809321 : Int) * (11964671234752856869786516029108199081782335903196297233188970347904100027850779849987359447403593201425253873129163867858718403548048207877948680881 : Int) = (10274979852581069617633103971234547033470202868885019589016913487767301459878939698408365605509344675948458152167958751921 : Int) * 2501788784835807881183428896170751117917289574593715322939657924738228750359604534911155472759191329578286474666383643011401 * 4782446586728182534397481 := rfl
  have hBridge15 : (q11EdgeS000G006082P06LogP5 * (q11EdgeS000G006082P06LogY ^ 2)) = N3.frac (10274979852581069617633103971234547033470202868885019589016913487767301459878939698408365605509344675948458152167958751921) (11964671234752856869786516029108199081782335903196297233188970347904100027850779849987359447403593201425253873129163867858718403548048207877948680881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11964671234752856869786516029108199081782335903196297233188970347904100027850779849987359447403593201425253873129163867858718403548048207877948680881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11964671234752856869786516029108199081782335903196297233188970347904100027850779849987359447403593201425253873129163867858718403548048207877948680881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (10274979852581069617633103971234547033470202868885019589016913487767301459878939698408365605509344675948458152167958751921 : Int) * 11964671234752856869786516029108199081782335903196297233188970347904100027850779849987359447403593201425253873129163867858718403548048207877948680881 = (10274979852581069617633103971234547033470202868885019589016913487767301459878939698408365605509344675948458152167958751921 : Int) * 11964671234752856869786516029108199081782335903196297233188970347904100027850779849987359447403593201425253873129163867858718403548048207877948680881 := rfl
  have hBridge19 : (q11EdgeS000G006082P06LogP5 * (q11EdgeS000G006082P06LogY ^ 2)) = q11EdgeS000G006082P06LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G006082P06LogY ^ 2) 5 q11EdgeS000G006082P06LogP5 q11EdgeS000G006082P06LogP6 q11EdgeS000G006082P06LogP5_exact hBridge19
def q11EdgeS000G006082P06LogPositive : QI := ⟨((374956570951 : Rat) / 549755813888), ((46869571369 : Rat) / 68719476736)⟩
theorem q11EdgeS000G006082P06LogPositive_exact : logPos q11EdgeS000G006082P06LogArgument q11EdgeS000G006082P06LogK = q11EdgeS000G006082P06LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G006082P06LogArgument q11EdgeS000G006082P06LogK q11EdgeS000G006082P06LogDown q11EdgeS000G006082P06LogUp q11EdgeS000G006082P06LogY q11EdgeS000G006082P06LogH0 q11EdgeS000G006082P06LogP6 q11EdgeS000G006082P06LogPositive
    q11EdgeS000G006082P06LogDown_exact q11EdgeS000G006082P06LogUp_exact q11EdgeS000G006082P06LogY_exact q11EdgeS000G006082P06LogH0_exact q11EdgeS000G006082P06LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G006082P06LogDown = N3.frac (1087368932915) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G006082P06LogUp = N3.frac (271842233229) (274877906944) := rfl
  have hBridge6 : q11EdgeS000G006082P06LogY = N3.frac (-12142694861) (2186880560691) := rfl
  have hBridge7 : q11EdgeS000G006082P06LogH0 = N3.frac (29187835783706036755265491702492174150705063762989348500671121299244160332526961916030213290036499512972590305773210383477484) (29187535823084425280473337121992096375701711703593345434296009121946002087528719573963480515523898845080008871107809168466345) := rfl
  have hBridge8 : q11EdgeS000G006082P06LogP6 = N3.frac (10274979852581069617633103971234547033470202868885019589016913487767301459878939698408365605509344675948458152167958751921) (11964671234752856869786516029108199081782335903196297233188970347904100027850779849987359447403593201425253873129163867858718403548048207877948680881) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1087368932915 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1087368932914 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G006082P06LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2186880560691 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2186880560690 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-12142694861 : Int) * 1 < (0 : Int) * 2186880560691 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12142694860 rfl
  have hBridge16 : q11EdgeS000G006082P06LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G006082P06LogY) = N3.frac (12142694861) (2186880560691) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-12142694861) (2186880560691))
  have hInt18 : (2186880560691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (29187535823084425280473337121992096375701711703593345434296009121946002087528719573963480515523898845080008871107809168466345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (63829654705975516138391026419217939988965068278922652062809701329464923638200662720474562914946757635938937146803499664644311030163444395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-12142694861 : Int) * (29187835783706036755265491702492174150705063762989348500671121299244160332526961916030213290036499512972590305773210383477484 : Int) * (63829654705975516138391026419217939988965068278922652062809701329464923638200662720474562914946757635938937146803499664644311030163444395 : Int) = (-354418983574519200042839400786489863952483417281528084036837279651439708854035191601722784437660105138601275139770780354923884276009724 : Int) * 2186880560691 * 29187535823084425280473337121992096375701711703593345434296009121946002087528719573963480515523898845080008871107809168466345 := rfl
  have hBridge22 : (q11EdgeS000G006082P06LogY * q11EdgeS000G006082P06LogH0) = N3.frac (-354418983574519200042839400786489863952483417281528084036837279651439708854035191601722784437660105138601275139770780354923884276009724) (63829654705975516138391026419217939988965068278922652062809701329464923638200662720474562914946757635938937146803499664644311030163444395) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (63829654705975516138391026419217939988965068278922652062809701329464923638200662720474562914946757635938937146803499664644311030163444395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (63829654705975516138391026419217939988965068278922652062809701329464923638200662720474562914946757635938937146803499664644311030163444395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-354418983574519200042839400786489863952483417281528084036837279651439708854035191601722784437660105138601275139770780354923884276009724 : Int) * (63829654705975516138391026419217939988965068278922652062809701329464923638200662720474562914946757635938937146803499664644311030163444395 : Int) = (-708837967149038400085678801572979727904966834563056168073674559302879417708070383203445568875320210277202550279541560709847768552019448 : Int) * 1 * 63829654705975516138391026419217939988965068278922652062809701329464923638200662720474562914946757635938937146803499664644311030163444395 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G006082P06LogY * q11EdgeS000G006082P06LogH0)) = N3.frac (-708837967149038400085678801572979727904966834563056168073674559302879417708070383203445568875320210277202550279541560709847768552019448) (63829654705975516138391026419217939988965068278922652062809701329464923638200662720474562914946757635938937146803499664644311030163444395) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2186880560691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (11964671234752856869786516029108199081782335903196297233188970347904100027850779849987359447403593201425253873129163867858718403548048207877948680881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (26165306938339806916212807351207597284673406103601618392351387448381491605604062154021961497600525824500934890395725258006892335923836068602826134539965111848771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (12142694861 : Int) * (10274979852581069617633103971234547033470202868885019589016913487767301459878939698408365605509344675948458152167958751921 : Int) * (26165306938339806916212807351207597284673406103601618392351387448381491605604062154021961497600525824500934890395725258006892335923836068602826134539965111848771 : Int) = (124765945052814691631916726574988426088981427372637584163440007449993597800709798757992150917427472884117053105203428745811100577981 : Int) * 2186880560691 * 11964671234752856869786516029108199081782335903196297233188970347904100027850779849987359447403593201425253873129163867858718403548048207877948680881 := rfl
  have hBridge32 : ((-q11EdgeS000G006082P06LogY) * q11EdgeS000G006082P06LogP6) = N3.frac (124765945052814691631916726574988426088981427372637584163440007449993597800709798757992150917427472884117053105203428745811100577981) (26165306938339806916212807351207597284673406103601618392351387448381491605604062154021961497600525824500934890395725258006892335923836068602826134539965111848771) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2186880560691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2186880560691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4782446586728182534397481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-12142694861 : Int) * (-12142694861 : Int) * (4782446586728182534397481 : Int) = (147445038487355809321 : Int) * 2186880560691 * 2186880560691 := rfl
  have hBridge37 : (q11EdgeS000G006082P06LogY * q11EdgeS000G006082P06LogY) = N3.frac (147445038487355809321) (4782446586728182534397481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G006082P06LogY ^ 2) = (q11EdgeS000G006082P06LogY * q11EdgeS000G006082P06LogY) := pow_two q11EdgeS000G006082P06LogY
  have hBridge39 : (q11EdgeS000G006082P06LogY ^ 2) = N3.frac (147445038487355809321) (4782446586728182534397481) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4782446586728182534397481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4782446586728182534397481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4782446586728182534397481 - (147445038487355809321 : Int) * 1) * (4782446586728182534397481 : Int) = (4782299141689695178588160 : Int) * 1 * 4782446586728182534397481 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G006082P06LogY ^ 2)) = N3.frac (4782299141689695178588160) (4782446586728182534397481) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (26165306938339806916212807351207597284673406103601618392351387448381491605604062154021961497600525824500934890395725258006892335923836068602826134539965111848771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4782446586728182534397481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (26164500249834542014055778321026596411952441258529253007292010237370521155463879302951388157336580411673430711820704294208992041249817998731677384708876465602560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4782299141689695178588160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (124765945052814691631916726574988426088981427372637584163440007449993597800709798757992150917427472884117053105203428745811100577981 : Int) * 4782446586728182534397481 * (26164500249834542014055778321026596411952441258529253007292010237370521155463879302951388157336580411673430711820704294208992041249817998731677384708876465602560 : Int) = (124765945052814691631916726574988426088981427372637584163440007449993597800709798757992150917427472884117053105203428745811100577981 : Int) * 26165306938339806916212807351207597284673406103601618392351387448381491605604062154021961497600525824500934890395725258006892335923836068602826134539965111848771 * (4782299141689695178588160 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G006082P06LogY) * q11EdgeS000G006082P06LogP6) / ((1 : Rat) - (q11EdgeS000G006082P06LogY ^ 2))) = N3.frac (124765945052814691631916726574988426088981427372637584163440007449993597800709798757992150917427472884117053105203428745811100577981) (26164500249834542014055778321026596411952441258529253007292010237370521155463879302951388157336580411673430711820704294208992041249817998731677384708876465602560) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (26164500249834542014055778321026596411952441258529253007292010237370521155463879302951388157336580411673430711820704294208992041249817998731677384708876465602560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (13082250124917271007027889160513298205976220629264626503646005118685260577731939651475694078668290205836715355910352147104496020624908999365838692354438232801280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (124765945052814691631916726574988426088981427372637584163440007449993597800709798757992150917427472884117053105203428745811100577981 : Int) * (13082250124917271007027889160513298205976220629264626503646005118685260577731939651475694078668290205836715355910352147104496020624908999365838692354438232801280 : Int) = (124765945052814691631916726574988426088981427372637584163440007449993597800709798757992150917427472884117053105203428745811100577981 : Int) * 1 * 26164500249834542014055778321026596411952441258529253007292010237370521155463879302951388157336580411673430711820704294208992041249817998731677384708876465602560 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G006082P06LogY) * q11EdgeS000G006082P06LogP6) / ((1 : Rat) - (q11EdgeS000G006082P06LogY ^ 2)))) = N3.frac (124765945052814691631916726574988426088981427372637584163440007449993597800709798757992150917427472884117053105203428745811100577981) (13082250124917271007027889160513298205976220629264626503646005118685260577731939651475694078668290205836715355910352147104496020624908999365838692354438232801280) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS000G006082P06LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS000G006082P06LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS000G006082P06LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G006082P06LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((271842233229 : Int) * 1099511627776 - (1087368932915 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS000G006082P06LogUp - q11EdgeS000G006082P06LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1087368932915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1087368932915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (1087368932915 : Int) = (1 : Int) * 1099511627776 * (1087368932915 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G006082P06LogUp - q11EdgeS000G006082P06LogDown) / q11EdgeS000G006082P06LogDown) = N3.frac (1) (1087368932915) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (63829654705975516138391026419217939988965068278922652062809701329464923638200662720474562914946757635938937146803499664644311030163444395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (13082250124917271007027889160513298205976220629264626503646005118685260577731939651475694078668290205836715355910352147104496020624908999365838692354438232801280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (91575750874420897049195224123593087441833544404852385525522035830796824044123577560329858550678031440857007491372465029731472144374362995560870846481067629608960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-708837967149038400085678801572979727904966834563056168073674559302879417708070383203445568875320210277202550279541560709847768552019448 : Int) * 13082250124917271007027889160513298205976220629264626503646005118685260577731939651475694078668290205836715355910352147104496020624908999365838692354438232801280 - (124765945052814691631916726574988426088981427372637584163440007449993597800709798757992150917427472884117053105203428745811100577981 : Int) * 63829654705975516138391026419217939988965068278922652062809701329464923638200662720474562914946757635938937146803499664644311030163444395) * (91575750874420897049195224123593087441833544404852385525522035830796824044123577560329858550678031440857007491372465029731472144374362995560870846481067629608960 : Int) = (-1016962560568174406414604117812964500349632561401026300342759284367237533480033665264979277821527421444664263138555624259066155858323625961579827320490954806571 : Int) * 63829654705975516138391026419217939988965068278922652062809701329464923638200662720474562914946757635938937146803499664644311030163444395 * 13082250124917271007027889160513298205976220629264626503646005118685260577731939651475694078668290205836715355910352147104496020624908999365838692354438232801280 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G006082P06LogY * q11EdgeS000G006082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS000G006082P06LogY) * q11EdgeS000G006082P06LogP6) / ((1 : Rat) - (q11EdgeS000G006082P06LogY ^ 2))))) = N3.frac (-1016962560568174406414604117812964500349632561401026300342759284367237533480033665264979277821527421444664263138555624259066155858323625961579827320490954806571) (91575750874420897049195224123593087441833544404852385525522035830796824044123577560329858550678031440857007491372465029731472144374362995560870846481067629608960) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G006082P06LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (91575750874420897049195224123593087441833544404852385525522035830796824044123577560329858550678031440857007491372465029731472144374362995560870846481067629608960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (8733344161455239968223116314276989692862848701939810326149180968360597996151311641724572997157862800679875134598967078183314527928768443637930950782877696000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-1016962560568174406414604117812964500349632561401026300342759284367237533480033665264979277821527421444664263138555624259066155858323625961579827320490954806571 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 91575750874420897049195224123593087441833544404852385525522035830796824044123577560329858550678031440857007491372465029731472144374362995560870846481067629608960) * (8733344161455239968223116314276989692862848701939810326149180968360597996151311641724572997157862800679875134598967078183314527928768443637930950782877696000000000000000000000 : Int) = (5956507774896299045064649988348567730920285870518398671582273102656130476893206404613172907255529192970272136024501250854221516354591390897026968163841325725267433760327516357 : Int) * 91575750874420897049195224123593087441833544404852385525522035830796824044123577560329858550678031440857007491372465029731472144374362995560870846481067629608960 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G006082P06LogY * q11EdgeS000G006082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS000G006082P06LogY) * q11EdgeS000G006082P06LogP6) / ((1 : Rat) - (q11EdgeS000G006082P06LogY ^ 2))))) + ((q11EdgeS000G006082P06LogK : Rat) * L2.lo)) = N3.frac (5956507774896299045064649988348567730920285870518398671582273102656130476893206404613172907255529192970272136024501250854221516354591390897026968163841325725267433760327516357) (8733344161455239968223116314276989692862848701939810326149180968360597996151311641724572997157862800679875134598967078183314527928768443637930950782877696000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (63829654705975516138391026419217939988965068278922652062809701329464923638200662720474562914946757635938937146803499664644311030163444395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (13082250124917271007027889160513298205976220629264626503646005118685260577731939651475694078668290205836715355910352147104496020624908999365838692354438232801280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (91575750874420897049195224123593087441833544404852385525522035830796824044123577560329858550678031440857007491372465029731472144374362995560870846481067629608960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-708837967149038400085678801572979727904966834563056168073674559302879417708070383203445568875320210277202550279541560709847768552019448 : Int) * 13082250124917271007027889160513298205976220629264626503646005118685260577731939651475694078668290205836715355910352147104496020624908999365838692354438232801280 + (124765945052814691631916726574988426088981427372637584163440007449993597800709798757992150917427472884117053105203428745811100577981 : Int) * 63829654705975516138391026419217939988965068278922652062809701329464923638200662720474562914946757635938937146803499664644311030163444395) * (91575750874420897049195224123593087441833544404852385525522035830796824044123577560329858550678031440857007491372465029731472144374362995560870846481067629608960 : Int) = (-1016962560568174406414604116066241269610226878554192128292921319121497550263107486976819173521617052234727080526665511415081535480684882488731824879135546714837 : Int) * 63829654705975516138391026419217939988965068278922652062809701329464923638200662720474562914946757635938937146803499664644311030163444395 * 13082250124917271007027889160513298205976220629264626503646005118685260577731939651475694078668290205836715355910352147104496020624908999365838692354438232801280 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G006082P06LogY * q11EdgeS000G006082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS000G006082P06LogY) * q11EdgeS000G006082P06LogP6) / ((1 : Rat) - (q11EdgeS000G006082P06LogY ^ 2))))) = N3.frac (-1016962560568174406414604116066241269610226878554192128292921319121497550263107486976819173521617052234727080526665511415081535480684882488731824879135546714837) (91575750874420897049195224123593087441833544404852385525522035830796824044123577560329858550678031440857007491372465029731472144374362995560870846481067629608960) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (91575750874420897049195224123593087441833544404852385525522035830796824044123577560329858550678031440857007491372465029731472144374362995560870846481067629608960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1087368932915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (91575750874420897049195224123593087441833544404852385525522035830796824044123577560329858550678031440857007491372465029731472144374362995560870846481067629608960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-1016962560568174406414604116066241269610226878554192128292921319121497550263107486976819173521617052234727080526665511415081535480684882488731824879135546714837 : Int) * 1087368932915 + (1 : Int) * 91575750874420897049195224123593087441833544404852385525522035830796824044123577560329858550678031440857007491372465029731472144374362995560870846481067629608960) * (91575750874420897049195224123593087441833544404852385525522035830796824044123577560329858550678031440857007491372465029731472144374362995560870846481067629608960 : Int) = (-1016962560483956669359227525958252379437683993234789969451767845568083015582046243624178912605403915650148801012268017358576012690901038644532176660642770496213 : Int) * 91575750874420897049195224123593087441833544404852385525522035830796824044123577560329858550678031440857007491372465029731472144374362995560870846481067629608960 * 1087368932915 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G006082P06LogY * q11EdgeS000G006082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS000G006082P06LogY) * q11EdgeS000G006082P06LogP6) / ((1 : Rat) - (q11EdgeS000G006082P06LogY ^ 2))))) + ((q11EdgeS000G006082P06LogUp - q11EdgeS000G006082P06LogDown) / q11EdgeS000G006082P06LogDown)) = N3.frac (-1016962560483956669359227525958252379437683993234789969451767845568083015582046243624178912605403915650148801012268017358576012690901038644532176660642770496213) (91575750874420897049195224123593087441833544404852385525522035830796824044123577560329858550678031440857007491372465029731472144374362995560870846481067629608960) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G006082P06LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (91575750874420897049195224123593087441833544404852385525522035830796824044123577560329858550678031440857007491372465029731472144374362995560870846481067629608960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (8733344161455239968223116314276989692862848701939810326149180968360597996151311641724572997157862800679875134598967078183314527928768443637930950782877696000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-1016962560483956669359227525958252379437683993234789969451767845568083015582046243624178912605403915650148801012268017358576012690901038644532176660642770496213 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 91575750874420897049195224123593087441833544404852385525522035830796824044123577560329858550678031440857007491372465029731472144374362995560870846481067629608960) * (8733344161455239968223116314276989692862848701939810326149180968360597996151311641724572997157862800679875134598967078183314527928768443637930950782877696000000000000000000000 : Int) = (5956507774904330674354940090613843020261367851442035052572570895396380769044038529082128632854841697104912383434032428216792007254516150985640394639768921560563956935231487803 : Int) * 91575750874420897049195224123593087441833544404852385525522035830796824044123577560329858550678031440857007491372465029731472144374362995560870846481067629608960 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G006082P06LogY * q11EdgeS000G006082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS000G006082P06LogY) * q11EdgeS000G006082P06LogP6) / ((1 : Rat) - (q11EdgeS000G006082P06LogY ^ 2))))) + ((q11EdgeS000G006082P06LogUp - q11EdgeS000G006082P06LogDown) / q11EdgeS000G006082P06LogDown)) + ((q11EdgeS000G006082P06LogK : Rat) * L2.hi)) = N3.frac (5956507774904330674354940090613843020261367851442035052572570895396380769044038529082128632854841697104912383434032428216792007254516150985640394639768921560563956935231487803) (8733344161455239968223116314276989692862848701939810326149180968360597996151311641724572997157862800679875134598967078183314527928768443637930950782877696000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (8733344161455239968223116314276989692862848701939810326149180968360597996151311641724572997157862800679875134598967078183314527928768443637930950782877696000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (749913141902 : Int) * 8733344161455239968223116314276989692862848701939810326149180968360597996151311641724572997157862800679875134598967078183314527928768443637930950782877696000000000000000000000 ≤ (5956507774896299045064649988348567730920285870518398671582273102656130476893206404613172907255529192970272136024501250854221516354591390897026968163841325725267433760327516357 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8242983525543892459781739825101428751192208571865483860345072440897112208153924850667374597737188769839311380962933976975113794594628360677366280807802074739964160568335532032 rfl
  have hInt115 : (5956507774896299045064649988348567730920285870518398671582273102656130476893206404613172907255529192970272136024501250854221516354591390897026968163841325725267433760327516357 : Int) * 1099511627776 < ((749913141902 : Int)+1) * 8733344161455239968223116314276989692862848701939810326149180968360597996151311641724572997157862800679875134598967078183314527928768443637930950782877696000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 490360635911347508441376489175560941670640130074326465804108527463485787997386791057198399420674030840563753636033101208200733334140082960564669975075621260035839431664467967 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G006082P06LogY * q11EdgeS000G006082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS000G006082P06LogY) * q11EdgeS000G006082P06LogP6) / ((1 : Rat) - (q11EdgeS000G006082P06LogY ^ 2))))) + ((q11EdgeS000G006082P06LogK : Rat) * L2.lo))) = N3.frac (749913141902) 1099511627776 := root129_rdn_cert (749913141902 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (8733344161455239968223116314276989692862848701939810326149180968360597996151311641724572997157862800679875134598967078183314527928768443637930950782877696000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((749913141904 : Int)-1) * 8733344161455239968223116314276989692862848701939810326149180968360597996151311641724572997157862800679875134598967078183314527928768443637930950782877696000000000000000000000 < (5956507774904330674354940090613843020261367851442035052572570895396380769044038529082128632854841697104912383434032428216792007254516150985640394639768921560563956935231487803 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8340509158748922464512961854986870372739377085701702493008365748957499499776362641518086168168354666576428365305609883711467347623486464395481506410042970411937357646820016127 rfl
  have hInt119 : (5956507774904330674354940090613843020261367851442035052572570895396380769044038529082128632854841697104912383434032428216792007254516150985640394639768921560563956935231487803 : Int) * 1099511627776 ≤ (749913141904 : Int) * 8733344161455239968223116314276989692862848701939810326149180968360597996151311641724572997157862800679875134598967078183314527928768443637930950782877696000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 392835002706317503710154459290119320123471616238107833140815219403098496374949000206486828989508134103446769293357194471847180305281979242449444372834725588062642353179983872 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G006082P06LogY * q11EdgeS000G006082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS000G006082P06LogY) * q11EdgeS000G006082P06LogP6) / ((1 : Rat) - (q11EdgeS000G006082P06LogY ^ 2))))) + ((q11EdgeS000G006082P06LogUp - q11EdgeS000G006082P06LogDown) / q11EdgeS000G006082P06LogDown)) + ((q11EdgeS000G006082P06LogK : Rat) * L2.hi))) = N3.frac (749913141904) 1099511627776 := root129_rup_cert (749913141904 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G006082P06LogPositive.lo = N3.frac (374956570951) (549755813888) := rfl
  have hBridge122 : q11EdgeS000G006082P06LogPositive.hi = N3.frac (46869571369) (68719476736) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (749913141902 : Int) * 549755813888 = (374956570951 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G006082P06LogY * q11EdgeS000G006082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS000G006082P06LogY) * q11EdgeS000G006082P06LogP6) / ((1 : Rat) - (q11EdgeS000G006082P06LogY ^ 2))))) + ((q11EdgeS000G006082P06LogK : Rat) * L2.lo))) = q11EdgeS000G006082P06LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (749913141904 : Int) * 68719476736 = (46869571369 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G006082P06LogY * q11EdgeS000G006082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS000G006082P06LogY) * q11EdgeS000G006082P06LogP6) / ((1 : Rat) - (q11EdgeS000G006082P06LogY ^ 2))))) + ((q11EdgeS000G006082P06LogUp - q11EdgeS000G006082P06LogDown) / q11EdgeS000G006082P06LogDown)) + ((q11EdgeS000G006082P06LogK : Rat) * L2.hi))) = q11EdgeS000G006082P06LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G006082P06LogValue : QI := ⟨((374956570951 : Rat) / 549755813888), ((46869571369 : Rat) / 68719476736)⟩
theorem q11EdgeS000G006082P06LogValue_exact : logI q11EdgeS000G006082P06LogArgument = q11EdgeS000G006082P06LogValue := by
  refine q11LogI082_exact q11EdgeS000G006082P06LogArgument q11EdgeS000G006082P06LogK q11EdgeS000G006082P06LogPositive q11EdgeS000G006082P06LogValue q11EdgeS000G006082P06LogK_exact q11EdgeS000G006082P06LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G006082P06LogArgument = N3.frac (49450272249412102413371655878693594115426481) (25001242765487248743070321215970812025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25001242765487248743070321215970812025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25001242765487248743070321215970812024999999 rfl
  have hInt7 : (0 : Int) * 25001242765487248743070321215970812025000000 < (49450272249412102413371655878693594115426481 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 49450272249412102413371655878693594115426480 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G006082P06LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G006082P06LogPositive.lo = N3.frac (374956570951) (549755813888) := rfl
  have hBridge10 : q11EdgeS000G006082P06LogPositive.hi = N3.frac (46869571369) (68719476736) := rfl
  have hBridge11 : q11EdgeS000G006082P06LogValue.lo = N3.frac (374956570951) (549755813888) := rfl
  have hBridge12 : q11EdgeS000G006082P06LogValue.hi = N3.frac (46869571369) (68719476736) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (374956570951 : Int) * 549755813888 = (374956570951 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS000G006082P06LogPositive.lo = q11EdgeS000G006082P06LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (46869571369 : Int) * 68719476736 = (46869571369 : Int) * 68719476736 := rfl
  have hBridge20 : q11EdgeS000G006082P06LogPositive.hi = q11EdgeS000G006082P06LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G006082P06AtanMagnitude : Rat := ((7031857058890057354809 : Rat) / 57083734550000000000)
def q11EdgeS000G006082P06AtanReduced : Rat := ((57083734550000000000 : Rat) / 7031857058890057354809)
def q11EdgeS000G006082P06AtanRatio : Rat := ((57083734550000000000 : Rat) / 7031857058890057354809)
def q11EdgeS000G006082P06AtanDown : Rat := ((8925697631 : Rat) / 1099511627776)
def q11EdgeS000G006082P06AtanUp : Rat := ((278928051 : Rat) / 34359738368)
def q11EdgeS000G006082P06AtanIndex : Nat := 0
theorem q11EdgeS000G006082P06AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G006082P06AtanArgument = q11EdgeS000G006082P06AtanMagnitude := by
  have hBridge1 : q11EdgeS000G006082P06AtanArgument = N3.frac (7031857058890057354809) (57083734550000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (57083734550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 57083734549999999999 rfl
  have hInt5 : (0 : Int) * 57083734550000000000 ≤ (7031857058890057354809 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7031857058890057354809 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G006082P06AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G006082P06AtanMagnitude = N3.frac (7031857058890057354809) (57083734550000000000) := rfl
  have hInt8 : (57083734550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (57083734550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (7031857058890057354809 : Int) * 57083734550000000000 = (7031857058890057354809 : Int) * 57083734550000000000 := rfl
  have hBridge11 : q11EdgeS000G006082P06AtanArgument = q11EdgeS000G006082P06AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G006082P06AtanReduced_exact : q11AtanPArg082 q11EdgeS000G006082P06AtanMagnitude = q11EdgeS000G006082P06AtanReduced := by
  have hBridge1 : q11EdgeS000G006082P06AtanMagnitude = N3.frac (7031857058890057354809) (57083734550000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (57083734550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 57083734549999999999 rfl
  have hInt5 : (1 : Int) * 57083734550000000000 < (7031857058890057354809 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6974773324340057354808 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G006082P06AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (57083734550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (7031857058890057354809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (7031857058890057354809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 57083734550000000000 * (7031857058890057354809 : Int) = (57083734550000000000 : Int) * 1 * (7031857058890057354809 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G006082P06AtanMagnitude) = N3.frac (57083734550000000000) (7031857058890057354809) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G006082P06AtanReduced = N3.frac (57083734550000000000) (7031857058890057354809) := rfl
  have hInt14 : (7031857058890057354809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7031857058890057354809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (57083734550000000000 : Int) * 7031857058890057354809 = (57083734550000000000 : Int) * 7031857058890057354809 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G006082P06AtanMagnitude) = q11EdgeS000G006082P06AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G006082P06AtanIndex_exact : atIdx q11EdgeS000G006082P06AtanReduced = q11EdgeS000G006082P06AtanIndex := by
  have hBridge1 : q11EdgeS000G006082P06AtanReduced = N3.frac (57083734550000000000) (7031857058890057354809) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (7031857058890057354809 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7031857058890057354808 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (57083734550000000000 : Int) * 8 < (1 : Int) * 7031857058890057354809 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6575187182490057354808 rfl
  have hBridge13 : q11EdgeS000G006082P06AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G006082P06AtanIndex]
theorem q11EdgeS000G006082P06AtanRatio_exact : (q11EdgeS000G006082P06AtanReduced - (q11EdgeS000G006082P06AtanIndex : Rat) / 4) / (1 + q11EdgeS000G006082P06AtanReduced * ((q11EdgeS000G006082P06AtanIndex : Rat) / 4)) = q11EdgeS000G006082P06AtanRatio := by
  have hBridge1 : q11EdgeS000G006082P06AtanReduced = N3.frac (57083734550000000000) (7031857058890057354809) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G006082P06AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G006082P06AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G006082P06AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G006082P06AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (7031857058890057354809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7031857058890057354809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((57083734550000000000 : Int) * 1 - (0 : Int) * 7031857058890057354809) * (7031857058890057354809 : Int) = (57083734550000000000 : Int) * 7031857058890057354809 * 1 := rfl
  have hBridge16 : (q11EdgeS000G006082P06AtanReduced - ((q11EdgeS000G006082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (57083734550000000000) (7031857058890057354809) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (7031857058890057354809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (57083734550000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 7031857058890057354809 * 1 := rfl
  have hBridge22 : (q11EdgeS000G006082P06AtanReduced * ((q11EdgeS000G006082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G006082P06AtanReduced * ((q11EdgeS000G006082P06AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (7031857058890057354809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7031857058890057354809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (57083734550000000000 : Int) * 1 * (7031857058890057354809 : Int) = (57083734550000000000 : Int) * 7031857058890057354809 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G006082P06AtanReduced - ((q11EdgeS000G006082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G006082P06AtanReduced * ((q11EdgeS000G006082P06AtanIndex : Rat) / (4 : Rat))))) = N3.frac (57083734550000000000) (7031857058890057354809) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G006082P06AtanRatio = N3.frac (57083734550000000000) (7031857058890057354809) := rfl
  have hInt35 : (7031857058890057354809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (7031857058890057354809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (57083734550000000000 : Int) * 7031857058890057354809 = (57083734550000000000 : Int) * 7031857058890057354809 := rfl
  have hBridge38 : ((q11EdgeS000G006082P06AtanReduced - ((q11EdgeS000G006082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G006082P06AtanReduced * ((q11EdgeS000G006082P06AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G006082P06AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G006082P06AtanDown_exact : rdn q11EdgeS000G006082P06AtanRatio = q11EdgeS000G006082P06AtanDown := by
  have hBridge1 : q11EdgeS000G006082P06AtanRatio = N3.frac (57083734550000000000) (7031857058890057354809) := rfl
  have hInt2 : 0 < (7031857058890057354809 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (8925697631 : Int) * 7031857058890057354809 ≤ (57083734550000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2537978439527182242521 rfl
  have hInt4 : (57083734550000000000 : Int) * 1099511627776 < ((8925697631 : Int)+1) * 7031857058890057354809 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4493878619362875112287 rfl
  have hBridge5 : (rdn q11EdgeS000G006082P06AtanRatio) = N3.frac (8925697631) 1099511627776 := root129_rdn_cert (8925697631 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G006082P06AtanDown = N3.frac (8925697631) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (8925697631 : Int) * 1099511627776 = (8925697631 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G006082P06AtanRatio) = q11EdgeS000G006082P06AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G006082P06AtanUp_exact : rup q11EdgeS000G006082P06AtanRatio = q11EdgeS000G006082P06AtanUp := by
  have hBridge1 : q11EdgeS000G006082P06AtanRatio = N3.frac (57083734550000000000) (7031857058890057354809) := rfl
  have hInt2 : 0 < (7031857058890057354809 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((8925697632 : Int)-1) * 7031857058890057354809 < (57083734550000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2537978439527182242520 rfl
  have hInt4 : (57083734550000000000 : Int) * 1099511627776 ≤ (8925697632 : Int) * 7031857058890057354809 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4493878619362875112288 rfl
  have hBridge5 : (rup q11EdgeS000G006082P06AtanRatio) = N3.frac (8925697632) 1099511627776 := root129_rup_cert (8925697632 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G006082P06AtanUp = N3.frac (278928051) (34359738368) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (8925697632 : Int) * 34359738368 = (278928051 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G006082P06AtanRatio) = q11EdgeS000G006082P06AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G006082P06AtanH0 : Rat := ((8947299289012746453410516087759680738882352591364815189352064340635570060730257945924303880402870668952674464520251865822213 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS000G006082P06AtanH1 : Rat := ((2466967483492196319996024058106705750410156828464427290730134295541608788174636508214722179545960507 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS000G006082P06AtanH2 : Rat := ((1224367383507154877102633426599017582654986083877722954464395449955539925893 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS000G006082P06AtanH3 : Rat := ((144681246410271954950579502787974191869551925731775 : Rat) / (693 * 2 ^ 160))
def q11EdgeS000G006082P06AtanH4 : Rat := ((13297467003057120570658487 : Rat) / (99 * 2 ^ 80))
def q11EdgeS000G006082P06AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G006082P06AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G006082P06AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G006082P06AtanP1 : Rat := ((79668078200039012161 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G006082P06AtanP2 : Rat := ((6347002684087531287786599502348705889921 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G006082P06AtanP3 : Rat := ((505653506171742948570908568973889452660454967414519246329281 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G006082P06AtanP4 : Rat := ((40284443071814326493038708647622181677717413371681762679488246636349596569386241 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G006082P06AtanP5 : Rat := ((3209384160890323562106652551233033205435991214815650696506270770772002608903699752905696143705076801 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G006082P06AtanP6 : Rat := ((255685468303776884180810855398009794062370977036375073237613020306530042989562919643882648770390513554849139792677976961 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G006082P06AtanH6_exact : hsum (-q11EdgeS000G006082P06AtanDown ^ 2) 6 0 = q11EdgeS000G006082P06AtanH6 := by
  have hBridge1 : q11EdgeS000G006082P06AtanDown = N3.frac (8925697631) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8925697631 : Int) * (8925697631 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (79668078200039012161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G006082P06AtanDown * q11EdgeS000G006082P06AtanDown) = N3.frac (79668078200039012161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G006082P06AtanDown ^ 2) = (q11EdgeS000G006082P06AtanDown * q11EdgeS000G006082P06AtanDown) := pow_two q11EdgeS000G006082P06AtanDown
  have hBridge8 : (q11EdgeS000G006082P06AtanDown ^ 2) = N3.frac (79668078200039012161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G006082P06AtanDown ^ 2)) = N3.frac (-79668078200039012161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (79668078200039012161) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G006082P06AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G006082P06AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G006082P06AtanH5_exact : hsum (-q11EdgeS000G006082P06AtanDown ^ 2) 5 1 = q11EdgeS000G006082P06AtanH5 := by
  have hBridge1 : q11EdgeS000G006082P06AtanDown = N3.frac (8925697631) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8925697631 : Int) * (8925697631 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (79668078200039012161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G006082P06AtanDown * q11EdgeS000G006082P06AtanDown) = N3.frac (79668078200039012161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G006082P06AtanDown ^ 2) = (q11EdgeS000G006082P06AtanDown * q11EdgeS000G006082P06AtanDown) := pow_two q11EdgeS000G006082P06AtanDown
  have hBridge8 : (q11EdgeS000G006082P06AtanDown ^ 2) = N3.frac (79668078200039012161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G006082P06AtanDown ^ 2)) = N3.frac (-79668078200039012161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (79668078200039012161) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G006082P06AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G006082P06AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-79668078200039012161 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G006082P06AtanDown ^ 2)) * q11EdgeS000G006082P06AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G006082P06AtanDown ^ 2)) * q11EdgeS000G006082P06AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G006082P06AtanDown ^ 2)) * q11EdgeS000G006082P06AtanH6)) = q11EdgeS000G006082P06AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G006082P06AtanDown ^ 2) 5 0 q11EdgeS000G006082P06AtanH6 q11EdgeS000G006082P06AtanH5 q11EdgeS000G006082P06AtanH6_exact hBridge33
private theorem root158SharedFracBridge_7f27c62cc7d5ff81 : q11EdgeS000G006082P06AtanH4 = N3.frac (13297467003057120570658487) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G006082P06AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G006082P06AtanH4_exact : hsum (-q11EdgeS000G006082P06AtanDown ^ 2) 4 2 = q11EdgeS000G006082P06AtanH4 := by
  have hBridge1 : q11EdgeS000G006082P06AtanDown = N3.frac (8925697631) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8925697631 : Int) * (8925697631 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (79668078200039012161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G006082P06AtanDown * q11EdgeS000G006082P06AtanDown) = N3.frac (79668078200039012161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G006082P06AtanDown ^ 2) = (q11EdgeS000G006082P06AtanDown * q11EdgeS000G006082P06AtanDown) := pow_two q11EdgeS000G006082P06AtanDown
  have hBridge8 : (q11EdgeS000G006082P06AtanDown ^ 2) = N3.frac (79668078200039012161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G006082P06AtanDown ^ 2)) = N3.frac (-79668078200039012161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (79668078200039012161) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G006082P06AtanH4 = N3.frac (13297467003057120570658487) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_7f27c62cc7d5ff81
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G006082P06AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-79668078200039012161 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-79668078200039012161 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G006082P06AtanDown ^ 2)) * q11EdgeS000G006082P06AtanH5) = N3.frac (-79668078200039012161) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-79668078200039012161 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13297467003057120570658487 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G006082P06AtanDown ^ 2)) * q11EdgeS000G006082P06AtanH5)) = N3.frac (13297467003057120570658487) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13297467003057120570658487 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13297467003057120570658487 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G006082P06AtanDown ^ 2)) * q11EdgeS000G006082P06AtanH5)) = q11EdgeS000G006082P06AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G006082P06AtanDown ^ 2) 4 1 q11EdgeS000G006082P06AtanH5 q11EdgeS000G006082P06AtanH4 q11EdgeS000G006082P06AtanH5_exact hBridge33
private theorem root158SharedFracBridge_2d7d1095ed827856 : q11EdgeS000G006082P06AtanH3 = N3.frac (144681246410271954950579502787974191869551925731775) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G006082P06AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G006082P06AtanH3_exact : hsum (-q11EdgeS000G006082P06AtanDown ^ 2) 3 3 = q11EdgeS000G006082P06AtanH3 := by
  have hBridge1 : q11EdgeS000G006082P06AtanDown = N3.frac (8925697631) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8925697631 : Int) * (8925697631 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (79668078200039012161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G006082P06AtanDown * q11EdgeS000G006082P06AtanDown) = N3.frac (79668078200039012161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G006082P06AtanDown ^ 2) = (q11EdgeS000G006082P06AtanDown * q11EdgeS000G006082P06AtanDown) := pow_two q11EdgeS000G006082P06AtanDown
  have hBridge8 : (q11EdgeS000G006082P06AtanDown ^ 2) = N3.frac (79668078200039012161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G006082P06AtanDown ^ 2)) = N3.frac (-79668078200039012161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (79668078200039012161) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G006082P06AtanH3 = N3.frac (144681246410271954950579502787974191869551925731775) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_2d7d1095ed827856
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G006082P06AtanH4 = N3.frac (13297467003057120570658487) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_7f27c62cc7d5ff81
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-79668078200039012161 : Int) * (13297467003057120570658487 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-1059383641061993083613664419689582340770860407 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G006082P06AtanDown ^ 2)) * q11EdgeS000G006082P06AtanH4) = N3.frac (-1059383641061993083613664419689582340770860407) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-1059383641061993083613664419689582340770860407 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144681246410271954950579502787974191869551925731775 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G006082P06AtanDown ^ 2)) * q11EdgeS000G006082P06AtanH4)) = N3.frac (144681246410271954950579502787974191869551925731775) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144681246410271954950579502787974191869551925731775 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144681246410271954950579502787974191869551925731775 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G006082P06AtanDown ^ 2)) * q11EdgeS000G006082P06AtanH4)) = q11EdgeS000G006082P06AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G006082P06AtanDown ^ 2) 3 2 q11EdgeS000G006082P06AtanH4 q11EdgeS000G006082P06AtanH3 q11EdgeS000G006082P06AtanH4_exact hBridge33
private theorem root158SharedFracBridge_e5622f28ba338221 : q11EdgeS000G006082P06AtanH2 = N3.frac (1224367383507154877102633426599017582654986083877722954464395449955539925893) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G006082P06AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G006082P06AtanH2_exact : hsum (-q11EdgeS000G006082P06AtanDown ^ 2) 2 4 = q11EdgeS000G006082P06AtanH2 := by
  have hBridge1 : q11EdgeS000G006082P06AtanDown = N3.frac (8925697631) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8925697631 : Int) * (8925697631 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (79668078200039012161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G006082P06AtanDown * q11EdgeS000G006082P06AtanDown) = N3.frac (79668078200039012161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G006082P06AtanDown ^ 2) = (q11EdgeS000G006082P06AtanDown * q11EdgeS000G006082P06AtanDown) := pow_two q11EdgeS000G006082P06AtanDown
  have hBridge8 : (q11EdgeS000G006082P06AtanDown ^ 2) = N3.frac (79668078200039012161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G006082P06AtanDown ^ 2)) = N3.frac (-79668078200039012161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (79668078200039012161) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G006082P06AtanH2 = N3.frac (1224367383507154877102633426599017582654986083877722954464395449955539925893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e5622f28ba338221
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G006082P06AtanH3 = N3.frac (144681246410271954950579502787974191869551925731775) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_2d7d1095ed827856
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-79668078200039012161 : Int) * (144681246410271954950579502787974191869551925731775 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-11526476853092659718348283164989762692051331416196702775529508049115775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G006082P06AtanDown ^ 2)) * q11EdgeS000G006082P06AtanH3) = N3.frac (-11526476853092659718348283164989762692051331416196702775529508049115775) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-11526476853092659718348283164989762692051331416196702775529508049115775 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1224367383507154877102633426599017582654986083877722954464395449955539925893 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G006082P06AtanDown ^ 2)) * q11EdgeS000G006082P06AtanH3)) = N3.frac (1224367383507154877102633426599017582654986083877722954464395449955539925893) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1224367383507154877102633426599017582654986083877722954464395449955539925893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1224367383507154877102633426599017582654986083877722954464395449955539925893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G006082P06AtanDown ^ 2)) * q11EdgeS000G006082P06AtanH3)) = q11EdgeS000G006082P06AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G006082P06AtanDown ^ 2) 2 3 q11EdgeS000G006082P06AtanH3 q11EdgeS000G006082P06AtanH2 q11EdgeS000G006082P06AtanH3_exact hBridge33
private theorem root158SharedFracBridge_06a8723b8bc2ee28 : q11EdgeS000G006082P06AtanH1 = N3.frac (2466967483492196319996024058106705750410156828464427290730134295541608788174636508214722179545960507) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G006082P06AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G006082P06AtanH1_exact : hsum (-q11EdgeS000G006082P06AtanDown ^ 2) 1 5 = q11EdgeS000G006082P06AtanH1 := by
  have hBridge1 : q11EdgeS000G006082P06AtanDown = N3.frac (8925697631) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8925697631 : Int) * (8925697631 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (79668078200039012161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G006082P06AtanDown * q11EdgeS000G006082P06AtanDown) = N3.frac (79668078200039012161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G006082P06AtanDown ^ 2) = (q11EdgeS000G006082P06AtanDown * q11EdgeS000G006082P06AtanDown) := pow_two q11EdgeS000G006082P06AtanDown
  have hBridge8 : (q11EdgeS000G006082P06AtanDown ^ 2) = N3.frac (79668078200039012161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G006082P06AtanDown ^ 2)) = N3.frac (-79668078200039012161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (79668078200039012161) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G006082P06AtanH1 = N3.frac (2466967483492196319996024058106705750410156828464427290730134295541608788174636508214722179545960507) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_06a8723b8bc2ee28
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G006082P06AtanH2 = N3.frac (1224367383507154877102633426599017582654986083877722954464395449955539925893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e5622f28ba338221
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-79668078200039012161 : Int) * (1224367383507154877102633426599017582654986083877722954464395449955539925893 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-97542996454825170226012519126941955966894857506658558698761493054995102003327061799030865784773 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G006082P06AtanDown ^ 2)) * q11EdgeS000G006082P06AtanH2) = N3.frac (-97542996454825170226012519126941955966894857506658558698761493054995102003327061799030865784773) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-97542996454825170226012519126941955966894857506658558698761493054995102003327061799030865784773 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2466967483492196319996024058106705750410156828464427290730134295541608788174636508214722179545960507 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G006082P06AtanDown ^ 2)) * q11EdgeS000G006082P06AtanH2)) = N3.frac (2466967483492196319996024058106705750410156828464427290730134295541608788174636508214722179545960507) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2466967483492196319996024058106705750410156828464427290730134295541608788174636508214722179545960507 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2466967483492196319996024058106705750410156828464427290730134295541608788174636508214722179545960507 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G006082P06AtanDown ^ 2)) * q11EdgeS000G006082P06AtanH2)) = q11EdgeS000G006082P06AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G006082P06AtanDown ^ 2) 1 4 q11EdgeS000G006082P06AtanH2 q11EdgeS000G006082P06AtanH1 q11EdgeS000G006082P06AtanH2_exact hBridge33
private theorem root158SharedFracBridge_7ea1a391bbcd4bcf : q11EdgeS000G006082P06AtanH0 = N3.frac (8947299289012746453410516087759680738882352591364815189352064340635570060730257945924303880402870668952674464520251865822213) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G006082P06AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G006082P06AtanH0_exact : hsum (-q11EdgeS000G006082P06AtanDown ^ 2) 0 6 = q11EdgeS000G006082P06AtanH0 := by
  have hBridge1 : q11EdgeS000G006082P06AtanDown = N3.frac (8925697631) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8925697631 : Int) * (8925697631 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (79668078200039012161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G006082P06AtanDown * q11EdgeS000G006082P06AtanDown) = N3.frac (79668078200039012161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G006082P06AtanDown ^ 2) = (q11EdgeS000G006082P06AtanDown * q11EdgeS000G006082P06AtanDown) := pow_two q11EdgeS000G006082P06AtanDown
  have hBridge8 : (q11EdgeS000G006082P06AtanDown ^ 2) = N3.frac (79668078200039012161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G006082P06AtanDown ^ 2)) = N3.frac (-79668078200039012161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (79668078200039012161) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G006082P06AtanH0 = N3.frac (8947299289012746453410516087759680738882352591364815189352064340635570060730257945924303880402870668952674464520251865822213) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_7ea1a391bbcd4bcf
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G006082P06AtanH1 = N3.frac (2466967483492196319996024058106705750410156828464427290730134295541608788174636508214722179545960507) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_06a8723b8bc2ee28
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-79668078200039012161 : Int) * (2466967483492196319996024058106705750410156828464427290730134295541608788174636508214722179545960507 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-196538558391809747243843230755405670077980788444282606170329777773949558096793467417268712806916972730026365318198725627 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G006082P06AtanDown ^ 2)) * q11EdgeS000G006082P06AtanH1) = N3.frac (-196538558391809747243843230755405670077980788444282606170329777773949558096793467417268712806916972730026365318198725627) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-196538558391809747243843230755405670077980788444282606170329777773949558096793467417268712806916972730026365318198725627 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8947299289012746453410516087759680738882352591364815189352064340635570060730257945924303880402870668952674464520251865822213 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G006082P06AtanDown ^ 2)) * q11EdgeS000G006082P06AtanH1)) = N3.frac (8947299289012746453410516087759680738882352591364815189352064340635570060730257945924303880402870668952674464520251865822213) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8947299289012746453410516087759680738882352591364815189352064340635570060730257945924303880402870668952674464520251865822213 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8947299289012746453410516087759680738882352591364815189352064340635570060730257945924303880402870668952674464520251865822213 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G006082P06AtanDown ^ 2)) * q11EdgeS000G006082P06AtanH1)) = q11EdgeS000G006082P06AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G006082P06AtanDown ^ 2) 0 5 q11EdgeS000G006082P06AtanH1 q11EdgeS000G006082P06AtanH0 q11EdgeS000G006082P06AtanH1_exact hBridge33
theorem q11EdgeS000G006082P06AtanP0_exact : (q11EdgeS000G006082P06AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G006082P06AtanP0 := by
  have hBridge1 : q11EdgeS000G006082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G006082P06AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_455eee1fd0290de6 : q11EdgeS000G006082P06AtanP1 = N3.frac (79668078200039012161) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G006082P06AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G006082P06AtanP1_exact : (q11EdgeS000G006082P06AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G006082P06AtanP1 := by
  have hBridge1 : q11EdgeS000G006082P06AtanP1 = N3.frac (79668078200039012161) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_455eee1fd0290de6
  have hBridge2 : q11EdgeS000G006082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G006082P06AtanDown = N3.frac (8925697631) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (8925697631 : Int) * (8925697631 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (79668078200039012161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G006082P06AtanDown * q11EdgeS000G006082P06AtanDown) = N3.frac (79668078200039012161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G006082P06AtanDown ^ 2) = (q11EdgeS000G006082P06AtanDown * q11EdgeS000G006082P06AtanDown) := pow_two q11EdgeS000G006082P06AtanDown
  have hBridge10 : (q11EdgeS000G006082P06AtanDown ^ 2) = N3.frac (79668078200039012161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (79668078200039012161 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (79668078200039012161 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G006082P06AtanP0 * (q11EdgeS000G006082P06AtanDown ^ 2)) = N3.frac (79668078200039012161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (79668078200039012161 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (79668078200039012161 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G006082P06AtanP0 * (q11EdgeS000G006082P06AtanDown ^ 2)) = q11EdgeS000G006082P06AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G006082P06AtanDown ^ 2) 0 q11EdgeS000G006082P06AtanP0 q11EdgeS000G006082P06AtanP1 q11EdgeS000G006082P06AtanP0_exact hBridge19
private theorem root158SharedFracBridge_f5061ae6c03ce86f : q11EdgeS000G006082P06AtanP2 = N3.frac (6347002684087531287786599502348705889921) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G006082P06AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G006082P06AtanP2_exact : (q11EdgeS000G006082P06AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G006082P06AtanP2 := by
  have hBridge1 : q11EdgeS000G006082P06AtanP2 = N3.frac (6347002684087531287786599502348705889921) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_f5061ae6c03ce86f
  have hBridge2 : q11EdgeS000G006082P06AtanP1 = N3.frac (79668078200039012161) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_455eee1fd0290de6
  have hBridge3 : q11EdgeS000G006082P06AtanDown = N3.frac (8925697631) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (8925697631 : Int) * (8925697631 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (79668078200039012161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G006082P06AtanDown * q11EdgeS000G006082P06AtanDown) = N3.frac (79668078200039012161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G006082P06AtanDown ^ 2) = (q11EdgeS000G006082P06AtanDown * q11EdgeS000G006082P06AtanDown) := pow_two q11EdgeS000G006082P06AtanDown
  have hBridge10 : (q11EdgeS000G006082P06AtanDown ^ 2) = N3.frac (79668078200039012161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (79668078200039012161 : Int) * (79668078200039012161 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (6347002684087531287786599502348705889921 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G006082P06AtanP1 * (q11EdgeS000G006082P06AtanDown ^ 2)) = N3.frac (6347002684087531287786599502348705889921) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6347002684087531287786599502348705889921 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (6347002684087531287786599502348705889921 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G006082P06AtanP1 * (q11EdgeS000G006082P06AtanDown ^ 2)) = q11EdgeS000G006082P06AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G006082P06AtanDown ^ 2) 1 q11EdgeS000G006082P06AtanP1 q11EdgeS000G006082P06AtanP2 q11EdgeS000G006082P06AtanP1_exact hBridge19
private theorem root158SharedFracBridge_df1a5cdc20f7b605 : q11EdgeS000G006082P06AtanP3 = N3.frac (505653506171742948570908568973889452660454967414519246329281) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G006082P06AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G006082P06AtanP3_exact : (q11EdgeS000G006082P06AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G006082P06AtanP3 := by
  have hBridge1 : q11EdgeS000G006082P06AtanP3 = N3.frac (505653506171742948570908568973889452660454967414519246329281) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_df1a5cdc20f7b605
  have hBridge2 : q11EdgeS000G006082P06AtanP2 = N3.frac (6347002684087531287786599502348705889921) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_f5061ae6c03ce86f
  have hBridge3 : q11EdgeS000G006082P06AtanDown = N3.frac (8925697631) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (8925697631 : Int) * (8925697631 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (79668078200039012161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G006082P06AtanDown * q11EdgeS000G006082P06AtanDown) = N3.frac (79668078200039012161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G006082P06AtanDown ^ 2) = (q11EdgeS000G006082P06AtanDown * q11EdgeS000G006082P06AtanDown) := pow_two q11EdgeS000G006082P06AtanDown
  have hBridge10 : (q11EdgeS000G006082P06AtanDown ^ 2) = N3.frac (79668078200039012161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6347002684087531287786599502348705889921 : Int) * (79668078200039012161 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (505653506171742948570908568973889452660454967414519246329281 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G006082P06AtanP2 * (q11EdgeS000G006082P06AtanDown ^ 2)) = N3.frac (505653506171742948570908568973889452660454967414519246329281) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (505653506171742948570908568973889452660454967414519246329281 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (505653506171742948570908568973889452660454967414519246329281 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G006082P06AtanP2 * (q11EdgeS000G006082P06AtanDown ^ 2)) = q11EdgeS000G006082P06AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G006082P06AtanDown ^ 2) 2 q11EdgeS000G006082P06AtanP2 q11EdgeS000G006082P06AtanP3 q11EdgeS000G006082P06AtanP2_exact hBridge19
private theorem root158SharedFracBridge_c333826029de2d77 : q11EdgeS000G006082P06AtanP4 = N3.frac (40284443071814326493038708647622181677717413371681762679488246636349596569386241) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G006082P06AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G006082P06AtanP4_exact : (q11EdgeS000G006082P06AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G006082P06AtanP4 := by
  have hBridge1 : q11EdgeS000G006082P06AtanP4 = N3.frac (40284443071814326493038708647622181677717413371681762679488246636349596569386241) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c333826029de2d77
  have hBridge2 : q11EdgeS000G006082P06AtanP3 = N3.frac (505653506171742948570908568973889452660454967414519246329281) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_df1a5cdc20f7b605
  have hBridge3 : q11EdgeS000G006082P06AtanDown = N3.frac (8925697631) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (8925697631 : Int) * (8925697631 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (79668078200039012161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G006082P06AtanDown * q11EdgeS000G006082P06AtanDown) = N3.frac (79668078200039012161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G006082P06AtanDown ^ 2) = (q11EdgeS000G006082P06AtanDown * q11EdgeS000G006082P06AtanDown) := pow_two q11EdgeS000G006082P06AtanDown
  have hBridge10 : (q11EdgeS000G006082P06AtanDown ^ 2) = N3.frac (79668078200039012161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (505653506171742948570908568973889452660454967414519246329281 : Int) * (79668078200039012161 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (40284443071814326493038708647622181677717413371681762679488246636349596569386241 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G006082P06AtanP3 * (q11EdgeS000G006082P06AtanDown ^ 2)) = N3.frac (40284443071814326493038708647622181677717413371681762679488246636349596569386241) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (40284443071814326493038708647622181677717413371681762679488246636349596569386241 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (40284443071814326493038708647622181677717413371681762679488246636349596569386241 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G006082P06AtanP3 * (q11EdgeS000G006082P06AtanDown ^ 2)) = q11EdgeS000G006082P06AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G006082P06AtanDown ^ 2) 3 q11EdgeS000G006082P06AtanP3 q11EdgeS000G006082P06AtanP4 q11EdgeS000G006082P06AtanP3_exact hBridge19
private theorem root158SharedFracBridge_a355561506609e1d : q11EdgeS000G006082P06AtanP5 = N3.frac (3209384160890323562106652551233033205435991214815650696506270770772002608903699752905696143705076801) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G006082P06AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G006082P06AtanP5_exact : (q11EdgeS000G006082P06AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G006082P06AtanP5 := by
  have hBridge1 : q11EdgeS000G006082P06AtanP5 = N3.frac (3209384160890323562106652551233033205435991214815650696506270770772002608903699752905696143705076801) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_a355561506609e1d
  have hBridge2 : q11EdgeS000G006082P06AtanP4 = N3.frac (40284443071814326493038708647622181677717413371681762679488246636349596569386241) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c333826029de2d77
  have hBridge3 : q11EdgeS000G006082P06AtanDown = N3.frac (8925697631) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (8925697631 : Int) * (8925697631 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (79668078200039012161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G006082P06AtanDown * q11EdgeS000G006082P06AtanDown) = N3.frac (79668078200039012161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G006082P06AtanDown ^ 2) = (q11EdgeS000G006082P06AtanDown * q11EdgeS000G006082P06AtanDown) := pow_two q11EdgeS000G006082P06AtanDown
  have hBridge10 : (q11EdgeS000G006082P06AtanDown ^ 2) = N3.frac (79668078200039012161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (40284443071814326493038708647622181677717413371681762679488246636349596569386241 : Int) * (79668078200039012161 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (3209384160890323562106652551233033205435991214815650696506270770772002608903699752905696143705076801 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G006082P06AtanP4 * (q11EdgeS000G006082P06AtanDown ^ 2)) = N3.frac (3209384160890323562106652551233033205435991214815650696506270770772002608903699752905696143705076801) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3209384160890323562106652551233033205435991214815650696506270770772002608903699752905696143705076801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (3209384160890323562106652551233033205435991214815650696506270770772002608903699752905696143705076801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G006082P06AtanP4 * (q11EdgeS000G006082P06AtanDown ^ 2)) = q11EdgeS000G006082P06AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G006082P06AtanDown ^ 2) 4 q11EdgeS000G006082P06AtanP4 q11EdgeS000G006082P06AtanP5 q11EdgeS000G006082P06AtanP4_exact hBridge19
private theorem root158SharedFracBridge_4a0ba5283e611e8b : q11EdgeS000G006082P06AtanP6 = N3.frac (255685468303776884180810855398009794062370977036375073237613020306530042989562919643882648770390513554849139792677976961) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G006082P06AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G006082P06AtanP6_exact : (q11EdgeS000G006082P06AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G006082P06AtanP6 := by
  have hBridge1 : q11EdgeS000G006082P06AtanP6 = N3.frac (255685468303776884180810855398009794062370977036375073237613020306530042989562919643882648770390513554849139792677976961) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_4a0ba5283e611e8b
  have hBridge2 : q11EdgeS000G006082P06AtanP5 = N3.frac (3209384160890323562106652551233033205435991214815650696506270770772002608903699752905696143705076801) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_a355561506609e1d
  have hBridge3 : q11EdgeS000G006082P06AtanDown = N3.frac (8925697631) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (8925697631 : Int) * (8925697631 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (79668078200039012161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G006082P06AtanDown * q11EdgeS000G006082P06AtanDown) = N3.frac (79668078200039012161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G006082P06AtanDown ^ 2) = (q11EdgeS000G006082P06AtanDown * q11EdgeS000G006082P06AtanDown) := pow_two q11EdgeS000G006082P06AtanDown
  have hBridge10 : (q11EdgeS000G006082P06AtanDown ^ 2) = N3.frac (79668078200039012161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3209384160890323562106652551233033205435991214815650696506270770772002608903699752905696143705076801 : Int) * (79668078200039012161 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (255685468303776884180810855398009794062370977036375073237613020306530042989562919643882648770390513554849139792677976961 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G006082P06AtanP5 * (q11EdgeS000G006082P06AtanDown ^ 2)) = N3.frac (255685468303776884180810855398009794062370977036375073237613020306530042989562919643882648770390513554849139792677976961) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (255685468303776884180810855398009794062370977036375073237613020306530042989562919643882648770390513554849139792677976961 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (255685468303776884180810855398009794062370977036375073237613020306530042989562919643882648770390513554849139792677976961 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G006082P06AtanP5 * (q11EdgeS000G006082P06AtanDown ^ 2)) = q11EdgeS000G006082P06AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G006082P06AtanDown ^ 2) 5 q11EdgeS000G006082P06AtanP5 q11EdgeS000G006082P06AtanP6 q11EdgeS000G006082P06AtanP5_exact hBridge19
def q11EdgeS000G006082P06AtanSeries : QI := ⟨((1255096564312552558743076810001923469421355823097533990577474154566130619805666200551273286554605741462835726589827099511191230872444483539796780036185715342249 : Rat) / (45045 * 2 ^ 520)), ((1255096564453171722192060695879953785168007179092587649771557876229287642170718827255598894545043112773261195895289285502681103785805101980833316087032592499799 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS000G006082P06AtanShifted : QI := ⟨((1255096564312552558743076810001923469421355823097533990577474154566130619805666200551273286554605741462835726589827099511191230872444483539796780036185715342249 : Rat) / (45045 * 2 ^ 520)), ((1255096564453171722192060695879953785168007179092587649771557876229287642170718827255598894545043112773261195895289285502681103785805101980833316087032592499799 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS000G006082P06AtanPositive : QI := ⟨((4608335528529525157284570595234793219348227734449810992696110430402781952066289107772857990410013726843865875226592231325918655290856081290343458785542466053050793303118655557 : Rat) / (859165191650390625 * 2 ^ 520)), ((4608335528532207254990832152096279436890400178978993561301034403570211780763121509868688098856722518833766029661548786445697682348121053148687383039472843397351892942266093499 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS000G006082P06AtanValue : QI := ⟨((859091662303 : Rat) / 549755813888), ((26846614447 : Rat) / 17179869184)⟩
private theorem root158SharedFracBridge_674fb3be76874481 : q11EdgeS000G006082P06AtanSeries.lo = N3.frac (1255096564312552558743076810001923469421355823097533990577474154566130619805666200551273286554605741462835726589827099511191230872444483539796780036185715342249) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G006082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_887a0c5e2d5dbf5f : q11EdgeS000G006082P06AtanSeries.hi = N3.frac (1255096564453171722192060695879953785168007179092587649771557876229287642170718827255598894545043112773261195895289285502681103785805101980833316087032592499799) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G006082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G006082P06AtanSeries_exact : atser q11EdgeS000G006082P06AtanRatio = q11EdgeS000G006082P06AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G006082P06AtanRatio q11EdgeS000G006082P06AtanDown q11EdgeS000G006082P06AtanUp q11EdgeS000G006082P06AtanH0 q11EdgeS000G006082P06AtanP6 q11EdgeS000G006082P06AtanSeries
    q11EdgeS000G006082P06AtanDown_exact q11EdgeS000G006082P06AtanUp_exact q11EdgeS000G006082P06AtanH0_exact q11EdgeS000G006082P06AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G006082P06AtanDown = N3.frac (8925697631) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G006082P06AtanUp = N3.frac (278928051) (34359738368) := rfl
  have hBridge6 : q11EdgeS000G006082P06AtanH0 = N3.frac (8947299289012746453410516087759680738882352591364815189352064340635570060730257945924303880402870668952674464520251865822213) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_7ea1a391bbcd4bcf
  have hBridge7 : q11EdgeS000G006082P06AtanP6 = N3.frac (255685468303776884180810855398009794062370977036375073237613020306530042989562919643882648770390513554849139792677976961) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_4a0ba5283e611e8b
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (8925697631 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8925697631 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G006082P06AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (8925697631 : Int) * (8947299289012746453410516087759680738882352591364815189352064340635570060730257945924303880402870668952674464520251865822213 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (79860888067789055348009895315003970468358544112451641992352537110170484725394589477955485250636010055470271719082605630292656441277403 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G006082P06AtanDown * q11EdgeS000G006082P06AtanH0) = N3.frac (79860888067789055348009895315003970468358544112451641992352537110170484725394589477955485250636010055470271719082605630292656441277403) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (8925697631 : Int) * (255685468303776884180810855398009794062370977036375073237613020306530042989562919643882648770390513554849139792677976961 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (2282171178720146923485224827685099580977302495976728392024414035444750098542269909590846721771879669781390355609893650106670279391 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G006082P06AtanDown * q11EdgeS000G006082P06AtanP6) = N3.frac (2282171178720146923485224827685099580977302495976728392024414035444750098542269909590846721771879669781390355609893650106670279391) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (2282171178720146923485224827685099580977302495976728392024414035444750098542269909590846721771879669781390355609893650106670279391 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (2282171178720146923485224827685099580977302495976728392024414035444750098542269909590846721771879669781390355609893650106670279391 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G006082P06AtanDown * q11EdgeS000G006082P06AtanP6) / (13 : Rat)) = N3.frac (2282171178720146923485224827685099580977302495976728392024414035444750098542269909590846721771879669781390355609893650106670279391) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((79860888067789055348009895315003970468358544112451641992352537110170484725394589477955485250636010055470271719082605630292656441277403 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (2282171178720146923485224827685099580977302495976728392024414035444750098542269909590846721771879669781390355609893650106670279391 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (1255096564312552558743076810001923469421355823097533990577474154566130619805666200551273286554605741462835726589827099511191230872444483539796780036185715342249 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G006082P06AtanDown * q11EdgeS000G006082P06AtanH0) - ((q11EdgeS000G006082P06AtanDown * q11EdgeS000G006082P06AtanP6) / (13 : Rat))) = N3.frac (1255096564312552558743076810001923469421355823097533990577474154566130619805666200551273286554605741462835726589827099511191230872444483539796780036185715342249) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((79860888067789055348009895315003970468358544112451641992352537110170484725394589477955485250636010055470271719082605630292656441277403 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (2282171178720146923485224827685099580977302495976728392024414035444750098542269909590846721771879669781390355609893650106670279391 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (1255096564312552558743076825817369737951974002850142046435214250738836916924393957280462552186723924360766200054394881390317342457479647916359775275410751521879 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G006082P06AtanDown * q11EdgeS000G006082P06AtanH0) + ((q11EdgeS000G006082P06AtanDown * q11EdgeS000G006082P06AtanP6) / (13 : Rat))) = N3.frac (1255096564312552558743076825817369737951974002850142046435214250738836916924393957280462552186723924360766200054394881390317342457479647916359775275410751521879) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((278928051 : Int) * 1099511627776 - (8925697631 : Int) * 34359738368) * (1099511627776 : Int) = (1 : Int) * 34359738368 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS000G006082P06AtanUp - q11EdgeS000G006082P06AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((1255096564312552558743076825817369737951974002850142046435214250738836916924393957280462552186723924360766200054394881390317342457479647916359775275410751521879 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (1255096564453171722192060695879953785168007179092587649771557876229287642170718827255598894545043112773261195895289285502681103785805101980833316087032592499799 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G006082P06AtanDown * q11EdgeS000G006082P06AtanH0) + ((q11EdgeS000G006082P06AtanDown * q11EdgeS000G006082P06AtanP6) / (13 : Rat))) + (q11EdgeS000G006082P06AtanUp - q11EdgeS000G006082P06AtanDown)) = N3.frac (1255096564453171722192060695879953785168007179092587649771557876229287642170718827255598894545043112773261195895289285502681103785805101980833316087032592499799) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G006082P06AtanSeries.lo = N3.frac (1255096564312552558743076810001923469421355823097533990577474154566130619805666200551273286554605741462835726589827099511191230872444483539796780036185715342249) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_674fb3be76874481
  have hBridge52 : q11EdgeS000G006082P06AtanSeries.hi = N3.frac (1255096564453171722192060695879953785168007179092587649771557876229287642170718827255598894545043112773261195895289285502681103785805101980833316087032592499799) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_887a0c5e2d5dbf5f
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (1255096564312552558743076810001923469421355823097533990577474154566130619805666200551273286554605741462835726589827099511191230872444483539796780036185715342249 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (1255096564312552558743076810001923469421355823097533990577474154566130619805666200551273286554605741462835726589827099511191230872444483539796780036185715342249 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G006082P06AtanDown * q11EdgeS000G006082P06AtanH0) - ((q11EdgeS000G006082P06AtanDown * q11EdgeS000G006082P06AtanP6) / (13 : Rat))) = q11EdgeS000G006082P06AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (1255096564453171722192060695879953785168007179092587649771557876229287642170718827255598894545043112773261195895289285502681103785805101980833316087032592499799 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (1255096564453171722192060695879953785168007179092587649771557876229287642170718827255598894545043112773261195895289285502681103785805101980833316087032592499799 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G006082P06AtanDown * q11EdgeS000G006082P06AtanH0) + ((q11EdgeS000G006082P06AtanDown * q11EdgeS000G006082P06AtanP6) / (13 : Rat))) + (q11EdgeS000G006082P06AtanUp - q11EdgeS000G006082P06AtanDown)) = q11EdgeS000G006082P06AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_e8d52487af959a51 : q11EdgeS000G006082P06AtanShifted.lo = N3.frac (1255096564312552558743076810001923469421355823097533990577474154566130619805666200551273286554605741462835726589827099511191230872444483539796780036185715342249) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G006082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_20fce29be37c0f05 : q11EdgeS000G006082P06AtanShifted.hi = N3.frac (1255096564453171722192060695879953785168007179092587649771557876229287642170718827255598894545043112773261195895289285502681103785805101980833316087032592499799) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G006082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G006082P06AtanShifted_exact : atanS q11EdgeS000G006082P06AtanReduced = q11EdgeS000G006082P06AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G006082P06AtanReduced q11EdgeS000G006082P06AtanRatio q11EdgeS000G006082P06AtanIndex q11EdgeS000G006082P06AtanSeries q11EdgeS000G006082P06AtanShifted
    q11EdgeS000G006082P06AtanIndex_exact q11EdgeS000G006082P06AtanRatio_exact q11EdgeS000G006082P06AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G006082P06AtanSeries.lo = N3.frac (1255096564312552558743076810001923469421355823097533990577474154566130619805666200551273286554605741462835726589827099511191230872444483539796780036185715342249) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_674fb3be76874481
  have hBridge5 : q11EdgeS000G006082P06AtanSeries.hi = N3.frac (1255096564453171722192060695879953785168007179092587649771557876229287642170718827255598894545043112773261195895289285502681103785805101980833316087032592499799) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_887a0c5e2d5dbf5f
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (1255096564312552558743076810001923469421355823097533990577474154566130619805666200551273286554605741462835726589827099511191230872444483539796780036185715342249 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (1255096564312552558743076810001923469421355823097533990577474154566130619805666200551273286554605741462835726589827099511191230872444483539796780036185715342249 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G006082P06AtanSeries.lo) = N3.frac (1255096564312552558743076810001923469421355823097533990577474154566130619805666200551273286554605741462835726589827099511191230872444483539796780036185715342249) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (1255096564453171722192060695879953785168007179092587649771557876229287642170718827255598894545043112773261195895289285502681103785805101980833316087032592499799 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (1255096564453171722192060695879953785168007179092587649771557876229287642170718827255598894545043112773261195895289285502681103785805101980833316087032592499799 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G006082P06AtanSeries.hi) = N3.frac (1255096564453171722192060695879953785168007179092587649771557876229287642170718827255598894545043112773261195895289285502681103785805101980833316087032592499799) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G006082P06AtanShifted.lo = N3.frac (1255096564312552558743076810001923469421355823097533990577474154566130619805666200551273286554605741462835726589827099511191230872444483539796780036185715342249) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e8d52487af959a51
  have hBridge17 : q11EdgeS000G006082P06AtanShifted.hi = N3.frac (1255096564453171722192060695879953785168007179092587649771557876229287642170718827255598894545043112773261195895289285502681103785805101980833316087032592499799) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_20fce29be37c0f05
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (1255096564312552558743076810001923469421355823097533990577474154566130619805666200551273286554605741462835726589827099511191230872444483539796780036185715342249 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (1255096564312552558743076810001923469421355823097533990577474154566130619805666200551273286554605741462835726589827099511191230872444483539796780036185715342249 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G006082P06AtanSeries.lo) = q11EdgeS000G006082P06AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (1255096564453171722192060695879953785168007179092587649771557876229287642170718827255598894545043112773261195895289285502681103785805101980833316087032592499799 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (1255096564453171722192060695879953785168007179092587649771557876229287642170718827255598894545043112773261195895289285502681103785805101980833316087032592499799 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G006082P06AtanSeries.hi) = q11EdgeS000G006082P06AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G006082P06AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_b109a01860fe10b7 : q11EdgeS000G006082P06AtanPositive.lo = N3.frac (4608335528529525157284570595234793219348227734449810992696110430402781952066289107772857990410013726843865875226592231325918655290856081290343458785542466053050793303118655557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G006082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_bdd18e4bb4c3914e : q11EdgeS000G006082P06AtanPositive.hi = N3.frac (4608335528532207254990832152096279436890400178978993561301034403570211780763121509868688098856722518833766029661548786445697682348121053148687383039472843397351892942266093499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G006082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G006082P06AtanPositive_exact : atanP q11EdgeS000G006082P06AtanMagnitude = q11EdgeS000G006082P06AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G006082P06AtanMagnitude q11EdgeS000G006082P06AtanReduced q11EdgeS000G006082P06AtanShifted q11EdgeS000G006082P06AtanPositive
    q11EdgeS000G006082P06AtanReduced_exact q11EdgeS000G006082P06AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G006082P06AtanMagnitude = N3.frac (7031857058890057354809) (57083734550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (57083734550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 57083734549999999999 rfl
  have hInt7 : (1 : Int) * 57083734550000000000 < (7031857058890057354809 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6974773324340057354808 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G006082P06AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G006082P06AtanShifted.lo = N3.frac (1255096564312552558743076810001923469421355823097533990577474154566130619805666200551273286554605741462835726589827099511191230872444483539796780036185715342249) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e8d52487af959a51
  have hBridge24 : q11EdgeS000G006082P06AtanShifted.hi = N3.frac (1255096564453171722192060695879953785168007179092587649771557876229287642170718827255598894545043112773261195895289285502681103785805101980833316087032592499799) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_20fce29be37c0f05
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (1255096564453171722192060695879953785168007179092587649771557876229287642170718827255598894545043112773261195895289285502681103785805101980833316087032592499799 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4608335528529525157284570595234793219348227734449810992696110430402781952066289107772857990410013726843865875226592231325918655290856081290343458785542466053050793303118655557 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G006082P06AtanShifted.hi) = N3.frac (4608335528529525157284570595234793219348227734449810992696110430402781952066289107772857990410013726843865875226592231325918655290856081290343458785542466053050793303118655557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (1255096564312552558743076810001923469421355823097533990577474154566130619805666200551273286554605741462835726589827099511191230872444483539796780036185715342249 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4608335528532207254990832152096279436890400178978993561301034403570211780763121509868688098856722518833766029661548786445697682348121053148687383039472843397351892942266093499 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G006082P06AtanShifted.lo) = N3.frac (4608335528532207254990832152096279436890400178978993561301034403570211780763121509868688098856722518833766029661548786445697682348121053148687383039472843397351892942266093499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G006082P06AtanPositive.lo = N3.frac (4608335528529525157284570595234793219348227734449810992696110430402781952066289107772857990410013726843865875226592231325918655290856081290343458785542466053050793303118655557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b109a01860fe10b7
  have hBridge46 : q11EdgeS000G006082P06AtanPositive.hi = N3.frac (4608335528532207254990832152096279436890400178978993561301034403570211780763121509868688098856722518833766029661548786445697682348121053148687383039472843397351892942266093499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bdd18e4bb4c3914e
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4608335528529525157284570595234793219348227734449810992696110430402781952066289107772857990410013726843865875226592231325918655290856081290343458785542466053050793303118655557 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4608335528529525157284570595234793219348227734449810992696110430402781952066289107772857990410013726843865875226592231325918655290856081290343458785542466053050793303118655557 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G006082P06AtanShifted.hi) = q11EdgeS000G006082P06AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4608335528532207254990832152096279436890400178978993561301034403570211780763121509868688098856722518833766029661548786445697682348121053148687383039472843397351892942266093499 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4608335528532207254990832152096279436890400178978993561301034403570211780763121509868688098856722518833766029661548786445697682348121053148687383039472843397351892942266093499 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G006082P06AtanShifted.lo) = q11EdgeS000G006082P06AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G006082P06AtanValue_exact : atanI q11EdgeS000G006082P06AtanArgument = q11EdgeS000G006082P06AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G006082P06AtanArgument q11EdgeS000G006082P06AtanMagnitude q11EdgeS000G006082P06AtanPositive q11EdgeS000G006082P06AtanValue
    q11EdgeS000G006082P06AtanMagnitude_exact q11EdgeS000G006082P06AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G006082P06AtanArgument = N3.frac (7031857058890057354809) (57083734550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (57083734550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 57083734549999999999 rfl
  have hInt7 : (0 : Int) * 57083734550000000000 ≤ (7031857058890057354809 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7031857058890057354809 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G006082P06AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G006082P06AtanPositive.lo = N3.frac (4608335528529525157284570595234793219348227734449810992696110430402781952066289107772857990410013726843865875226592231325918655290856081290343458785542466053050793303118655557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b109a01860fe10b7
  have hBridge10 : q11EdgeS000G006082P06AtanPositive.hi = N3.frac (4608335528532207254990832152096279436890400178978993561301034403570211780763121509868688098856722518833766029661548786445697682348121053148687383039472843397351892942266093499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bdd18e4bb4c3914e
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1718183324606 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4608335528529525157284570595234793219348227734449810992696110430402781952066289107772857990410013726843865875226592231325918655290856081290343458785542466053050793303118655557 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1659795766348575733252940630594490180584540747026192124546667647548870670420674376455462148229516832905897168664015378664421901931555590045528343239342045120112748749737951232 rfl
  have hInt13 : (4608335528529525157284570595234793219348227734449810992696110430402781952066289107772857990410013726843865875226592231325918655290856081290343458785542466053050793303118655557 : Int) * 1099511627776 < ((1718183324606 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1289201832305058477441941967277493895647432072254004944298829545968936266760296930038875877946890222271336645066503489307781924490632560556215327265926793279887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS000G006082P06AtanPositive.lo) = N3.frac (1718183324606) 1099511627776 := root129_rdn_cert (1718183324606 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1718183324608 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4608335528532207254990832152096279436890400178978993561301034403570211780763121509868688098856722518833766029661548786445697682348121053148687383039472843397351892942266093499 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1659795782560861814942750845105776515927159869230746241747287990742094976686019550152514952718818732221530790523201203851174450023927283522420232340487268025878453218101428223 rfl
  have hInt17 : (4608335528532207254990832152096279436890400178978993561301034403570211780763121509868688098856722518833766029661548786445697682348121053148687383039472843397351892942266093499 : Int) * 1099511627776 ≤ (1718183324608 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1289201816092772395752131752766207560304812950049450827098209202775711960494951756341823073457588322955703023207317664121029376398260867079323438164781570374121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS000G006082P06AtanPositive.hi) = N3.frac (1718183324608) 1099511627776 := root129_rup_cert (1718183324608 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G006082P06AtanValue.lo = N3.frac (859091662303) (549755813888) := rfl
  have hBridge20 : q11EdgeS000G006082P06AtanValue.hi = N3.frac (26846614447) (17179869184) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1718183324606 : Int) * 549755813888 = (859091662303 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G006082P06AtanPositive.lo) = q11EdgeS000G006082P06AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1718183324608 : Int) * 17179869184 = (26846614447 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G006082P06AtanPositive.hi) = q11EdgeS000G006082P06AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G006082P06 : EV := ⟨⟨((-499676307553 : Rat) / 549755813888), ((-15614884611 : Rat) / 17179869184)⟩, ⟨((374956570951 : Rat) / 1099511627776), ((46869571369 : Rat) / 137438953472)⟩, ⟨((859091662303 : Rat) / 549755813888), ((26846614447 : Rat) / 17179869184)⟩⟩
theorem q11EdgeS000G006082P06AtU_exact : edge q11EdgeS000G006082P06U q11EdgeS000G006082Y = q11EdgeS000G006082P06 := by
  refine q11Edge082_exact q11EdgeS000G006082P06U q11EdgeS000G006082Y q11EdgeS000G006082P06LogArgument q11EdgeS000G006082P06AtanArgument q11EdgeS000G006082P06LogValue q11EdgeS000G006082P06AtanValue q11EdgeS000G006082P06
    q11EdgeS000G006082P06LogArgument_exact q11EdgeS000G006082P06AtanArgument_exact q11EdgeS000G006082P06LogValue_exact q11EdgeS000G006082P06AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G006082P06U = N3.frac (7031857058890057354809) (5000124275004297205000) := rfl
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
  have hInt18 : (0 : Int) * 5000124275004297205000 ≤ (7031857058890057354809 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7031857058890057354809 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G006082P06U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1000024855000859441 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1000024855000859440 rfl
  have hInt22 : (0 : Int) * 1000024855000859441 ≤ (11416746910000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11416746910000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G006082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G006082P06LogValue.lo = N3.frac (374956570951) (549755813888) := rfl
  have hBridge25 : q11EdgeS000G006082P06LogValue.hi = N3.frac (46869571369) (68719476736) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (374956570951 : Int) * (1099511627776 : Int) = (374956570951 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G006082P06LogValue.lo) = N3.frac (374956570951) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (46869571369 : Int) * (137438953472 : Int) = (46869571369 : Int) * 2 * 68719476736 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G006082P06LogValue.hi) = N3.frac (46869571369) (137438953472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G006082P06AtanValue.lo = N3.frac (859091662303) (549755813888) := rfl
  have hBridge37 : q11EdgeS000G006082P06AtanValue.hi = N3.frac (26846614447) (17179869184) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((374956570951 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-724555056825 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G006082P06LogValue.lo) - (1 : Rat)) = N3.frac (-724555056825) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5000124275004297205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (219907791227690667570577486643200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (7031857058890057354809 : Int) * (-724555056825 : Int) * (219907791227690667570577486643200 : Int) = (-203798703635574515125645767280857 : Int) * 5000124275004297205000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS000G006082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G006082P06LogValue.lo) - (1 : Rat))) = N3.frac (-203798703635574515125645767280857) (219907791227690667570577486643200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1000024855000859441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4295074047415833350987841536 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (11416746910000000 : Int) * (859091662303 : Int) * (4295074047415833350987841536 : Int) = (76625250632847958857265625 : Int) * 1000024855000859441 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS000G006082Y * q11EdgeS000G006082P06AtanValue.lo) = N3.frac (76625250632847958857265625) (4295074047415833350987841536) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (219907791227690667570577486643200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4295074047415833350987841536 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (219907791227690667570577486643200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-203798703635574515125645767280857 : Int) * 4295074047415833350987841536 + (76625250632847958857265625 : Int) * 219907791227690667570577486643200) * (219907791227690667570577486643200 : Int) = (-199875490803172699632153767280857 : Int) * 219907791227690667570577486643200 * 4295074047415833350987841536 := rfl
  have hBridge57 : ((q11EdgeS000G006082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G006082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS000G006082Y * q11EdgeS000G006082P06AtanValue.lo)) = N3.frac (-199875490803172699632153767280857) (219907791227690667570577486643200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((46869571369 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (-90569382103 : Int) * 137438953472 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G006082P06LogValue.hi) - (1 : Rat)) = N3.frac (-90569382103) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5000124275004297205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (687211847586533336158054645760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (7031857058890057354809 : Int) * (-90569382103 : Int) * (687211847586533336158054645760000 : Int) = (-636870948860291377635281765583327 : Int) * 5000124275004297205000 * 137438953472 := rfl
  have hBridge67 : (q11EdgeS000G006082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G006082P06LogValue.hi) - (1 : Rat))) = N3.frac (-636870948860291377635281765583327) (687211847586533336158054645760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1000024855000859441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (134221063981744792218370048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (11416746910000000 : Int) * (26846614447 : Int) * (134221063981744792218370048 : Int) = (2394539082279286006015625 : Int) * 1000024855000859441 * 17179869184 := rfl
  have hBridge72 : (q11EdgeS000G006082Y * q11EdgeS000G006082P06AtanValue.hi) = N3.frac (2394539082279286006015625) (134221063981744792218370048) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (687211847586533336158054645760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (134221063981744792218370048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (687211847586533336158054645760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-636870948860291377635281765583327 : Int) * 134221063981744792218370048 + (2394539082279286006015625 : Int) * 687211847586533336158054645760000) * (687211847586533336158054645760000 : Int) = (-624610908759021433284481765583327 : Int) * 687211847586533336158054645760000 * 134221063981744792218370048 := rfl
  have hBridge77 : ((q11EdgeS000G006082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G006082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS000G006082Y * q11EdgeS000G006082P06AtanValue.hi)) = N3.frac (-624610908759021433284481765583327) (687211847586533336158054645760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (219907791227690667570577486643200 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-999352615106 : Int) * 219907791227690667570577486643200 ≤ (-199875490803172699632153767280857 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 53622320093814007784936117895168 rfl
  have hInt80 : (-199875490803172699632153767280857 : Int) * 1099511627776 < ((-999352615106 : Int)+1) * 219907791227690667570577486643200 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 166285471133876659785641368748031 rfl
  have hBridge81 : (rdn ((q11EdgeS000G006082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G006082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS000G006082Y * q11EdgeS000G006082P06AtanValue.lo))) = N3.frac (-999352615106) 1099511627776 := root129_rdn_cert (-999352615106 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (687211847586533336158054645760000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-999352615104 : Int)-1) * 687211847586533336158054645760000 < (-624610908759021433284481765583327 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 462500035318831692636076269109247 rfl
  have hInt84 : (-624610908759021433284481765583327 : Int) * 1099511627776 ≤ (-999352615104 : Int) * 687211847586533336158054645760000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 224711812267701643521978376650752 rfl
  have hBridge85 : (rup ((q11EdgeS000G006082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G006082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS000G006082Y * q11EdgeS000G006082P06AtanValue.hi))) = N3.frac (-999352615104) 1099511627776 := root129_rup_cert (-999352615104 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G006082P06.g.lo = N3.frac (-499676307553) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-999352615106 : Int) * 549755813888 = (-499676307553 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G006082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G006082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS000G006082Y * q11EdgeS000G006082P06AtanValue.lo))) = q11EdgeS000G006082P06.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G006082P06.g.hi = N3.frac (-15614884611) (17179869184) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-999352615104 : Int) * 17179869184 = (-15614884611 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G006082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G006082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS000G006082Y * q11EdgeS000G006082P06AtanValue.hi))) = q11EdgeS000G006082P06.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G006082P06.l.lo = N3.frac (374956570951) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (374956570951 : Int) * 1099511627776 = (374956570951 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G006082P06LogValue.lo) = q11EdgeS000G006082P06.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G006082P06.l.hi = N3.frac (46869571369) (137438953472) := rfl
  have hInt102 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (46869571369 : Int) * 137438953472 = (46869571369 : Int) * 137438953472 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G006082P06LogValue.hi) = q11EdgeS000G006082P06.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G006082P06.a.lo = N3.frac (859091662303) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (859091662303 : Int) * 549755813888 = (859091662303 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS000G006082P06AtanValue.lo = q11EdgeS000G006082P06.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G006082P06.a.hi = N3.frac (26846614447) (17179869184) := rfl
  have hInt112 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (26846614447 : Int) * 17179869184 = (26846614447 : Int) * 17179869184 := rfl
  have hBridge115 : q11EdgeS000G006082P06AtanValue.hi = q11EdgeS000G006082P06.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G006082P06_exact : edge (q11EdgeS000G006082X - pinnedEdge 6) q11EdgeS000G006082Y = q11EdgeS000G006082P06 := by
  rw [q11EdgeS000G006082P06U_exact]
  exact q11EdgeS000G006082P06AtU_exact

end Li2Lean.P0.Q11Data
end
