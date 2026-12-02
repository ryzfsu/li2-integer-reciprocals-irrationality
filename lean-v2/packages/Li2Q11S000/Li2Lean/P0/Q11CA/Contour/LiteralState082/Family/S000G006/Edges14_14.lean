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
def q11EdgeS000G006082E0U : Rat := ((12031981333894354559809 : Rat) / 5000124275004297205000)
def q11EdgeS000G006082E0LogArgument : Rat := ((144771833371932346490913010169445150158116481 : Rat) / 25001242765487248743070321215970812025000000)
def q11EdgeS000G006082E0AtanArgument : Rat := ((12031981333894354559809 : Rat) / 57083734550000000000)
theorem q11EdgeS000G006082E0U_exact : q11EdgeS000G006082X = q11EdgeS000G006082E0U := by
  have hBridge1 : q11EdgeS000G006082X = N3.frac (12031981333894354559809) (5000124275004297205000) := rfl
  have hBridge2 : q11EdgeS000G006082E0U = N3.frac (12031981333894354559809) (5000124275004297205000) := rfl
  have hInt3 : (5000124275004297205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5000124275004297205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12031981333894354559809 : Int) * 5000124275004297205000 = (12031981333894354559809 : Int) * 5000124275004297205000 := rfl
  have hBridge6 : q11EdgeS000G006082X = q11EdgeS000G006082E0U := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  exact hBridge6
theorem q11EdgeS000G006082E0LogArgument_exact : q11EdgeS000G006082E0U ^ 2 + q11EdgeS000G006082Y ^ 2 = q11EdgeS000G006082E0LogArgument := by
  have hBridge1 : q11EdgeS000G006082E0U = N3.frac (12031981333894354559809) (5000124275004297205000) := rfl
  have hInt2 : (5000124275004297205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5000124275004297205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25001242765487248743070321215970812025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12031981333894354559809 : Int) * (12031981333894354559809 : Int) * (25001242765487248743070321215970812025000000 : Int) = (144768574819182171627210510169445150158116481 : Int) * 5000124275004297205000 * 5000124275004297205000 := rfl
  have hBridge6 : (q11EdgeS000G006082E0U * q11EdgeS000G006082E0U) = N3.frac (144768574819182171627210510169445150158116481) (25001242765487248743070321215970812025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G006082E0U ^ 2) = (q11EdgeS000G006082E0U * q11EdgeS000G006082E0U) := pow_two q11EdgeS000G006082E0U
  have hBridge8 : (q11EdgeS000G006082E0U ^ 2) = N3.frac (144768574819182171627210510169445150158116481) (25001242765487248743070321215970812025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((144768574819182171627210510169445150158116481 : Int) * 1000049710619489949722812848638832481 + (130342110006994548100000000000000 : Int) * 25001242765487248743070321215970812025000000) * (25001242765487248743070321215970812025000000 : Int) = (144771833371932346490913010169445150158116481 : Int) * 25001242765487248743070321215970812025000000 * 1000049710619489949722812848638832481 := rfl
  have hBridge21 : ((q11EdgeS000G006082E0U ^ 2) + (q11EdgeS000G006082Y ^ 2)) = N3.frac (144771833371932346490913010169445150158116481) (25001242765487248743070321215970812025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G006082E0LogArgument = N3.frac (144771833371932346490913010169445150158116481) (25001242765487248743070321215970812025000000) := rfl
  have hInt23 : (25001242765487248743070321215970812025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25001242765487248743070321215970812025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (144771833371932346490913010169445150158116481 : Int) * 25001242765487248743070321215970812025000000 = (144771833371932346490913010169445150158116481 : Int) * 25001242765487248743070321215970812025000000 := rfl
  have hBridge26 : ((q11EdgeS000G006082E0U ^ 2) + (q11EdgeS000G006082Y ^ 2)) = q11EdgeS000G006082E0LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G006082E0AtanArgument_exact : q11EdgeS000G006082E0U / q11EdgeS000G006082Y = q11EdgeS000G006082E0AtanArgument := by
  have hBridge1 : q11EdgeS000G006082E0U = N3.frac (12031981333894354559809) (5000124275004297205000) := rfl
  have hBridge2 : q11EdgeS000G006082Y = N3.frac (11416746910000000) (1000024855000859441) := rfl
  have hInt3 : (5000124275004297205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1000024855000859441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (57083734550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (11416746910000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (12031981333894354559809 : Int) * 1000024855000859441 * (57083734550000000000 : Int) = (12031981333894354559809 : Int) * 5000124275004297205000 * (11416746910000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G006082E0U / q11EdgeS000G006082Y) = N3.frac (12031981333894354559809) (57083734550000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G006082E0AtanArgument = N3.frac (12031981333894354559809) (57083734550000000000) := rfl
  have hInt10 : (57083734550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (57083734550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12031981333894354559809 : Int) * 57083734550000000000 = (12031981333894354559809 : Int) * 57083734550000000000 := rfl
  have hBridge13 : (q11EdgeS000G006082E0U / q11EdgeS000G006082Y) = q11EdgeS000G006082E0AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G006082E0LogK : Int := 3
def q11EdgeS000G006082E0LogDown : Rat := ((397926004269 : Rat) / 549755813888)
def q11EdgeS000G006082E0LogUp : Rat := ((795852008539 : Rat) / 1099511627776)
def q11EdgeS000G006082E0LogY : Rat := ((-151829809619 : Rat) / 947681818157)
theorem q11EdgeS000G006082E0LogK_exact : logRed q11EdgeS000G006082E0LogArgument = q11EdgeS000G006082E0LogK := by
  have hBridge1 : q11EdgeS000G006082E0LogArgument = N3.frac (144771833371932346490913010169445150158116481) (25001242765487248743070321215970812025000000) := rfl
  have hInt2 : (25001242765487248743070321215970812025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-2943337754832462191643934857576091845958079 : Int) * 144771833371932346490913010169445150158116481 + (17043648869653227439014173890001386639793741 : Int) * 25001242765487248743070321215970812025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G006082E0LogArgument.num = (144771833371932346490913010169445150158116481 : Int) ∧ q11EdgeS000G006082E0LogArgument.den = (25001242765487248743070321215970812025000000 : Nat) := N3.canonical hInt2 (-2943337754832462191643934857576091845958079) (17043648869653227439014173890001386639793741) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 146 ≤ 144771833371932346490913010169445150158116481 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (144771833371932346490913010169445150158116481 : Nat) < 2 ^ (146 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 144771833371932346490913010169445150158116481 = 146 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25001242765487248743070321215970812025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25001242765487248743070321215970812025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25001242765487248743070321215970812025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (25001242765487248743070321215970812025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (100004971061948994972281284863883248100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (144771833371932346490913010169445150158116481 : Int) * 1 * (100004971061948994972281284863883248100000000 : Int) = (144771833371932346490913010169445150158116481 : Int) * 25001242765487248743070321215970812025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS000G006082E0LogArgument / pow2z (2 : Int)) = N3.frac (144771833371932346490913010169445150158116481) (100004971061948994972281284863883248100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (100004971061948994972281284863883248100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 100004971061948994972281284863883248099999999 rfl
  have hInt41 : (4 : Int) * 100004971061948994972281284863883248100000000 < (144771833371932346490913010169445150158116481 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34295615868001059583613891052802458074349442 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS000G006082E0LogArgument / pow2z (2 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (146 : Int) - 144 = 2 := rfl
  have he : (Nat.log2 q11EdgeS000G006082E0LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G006082E0LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 144771833371932346490913010169445150158116481 : Int) - (Nat.log2 25001242765487248743070321215970812025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS000G006082E0LogArgument (2) he hBridge42
theorem q11EdgeS000G006082E0LogDown_exact : rdn (q11EdgeS000G006082E0LogArgument / pow2z q11EdgeS000G006082E0LogK) = q11EdgeS000G006082E0LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G006082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS000G006082E0LogK]
  have hBridge8 : pow2z q11EdgeS000G006082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G006082E0LogArgument = N3.frac (144771833371932346490913010169445150158116481) (25001242765487248743070321215970812025000000) := rfl
  have hInt10 : (25001242765487248743070321215970812025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (200009942123897989944562569727766496200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (144771833371932346490913010169445150158116481 : Int) * 1 * (200009942123897989944562569727766496200000000 : Int) = (144771833371932346490913010169445150158116481 : Int) * 25001242765487248743070321215970812025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS000G006082E0LogArgument / pow2z q11EdgeS000G006082E0LogK) = N3.frac (144771833371932346490913010169445150158116481) (200009942123897989944562569727766496200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (200009942123897989944562569727766496200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (795852008538 : Int) * 200009942123897989944562569727766496200000000 ≤ (144771833371932346490913010169445150158116481 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15824173569957014165036759666651246922976256 rfl
  have hInt18 : (144771833371932346490913010169445150158116481 : Int) * 1099511627776 < ((795852008538 : Int)+1) * 200009942123897989944562569727766496200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 184185768553940975779525810061115249277023743 rfl
  have hBridge19 : (rdn (q11EdgeS000G006082E0LogArgument / pow2z q11EdgeS000G006082E0LogK)) = N3.frac (795852008538) 1099511627776 := root129_rdn_cert (795852008538 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G006082E0LogDown = N3.frac (397926004269) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (795852008538 : Int) * 549755813888 = (397926004269 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G006082E0LogArgument / pow2z q11EdgeS000G006082E0LogK)) = q11EdgeS000G006082E0LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G006082E0LogUp_exact : rup (q11EdgeS000G006082E0LogArgument / pow2z q11EdgeS000G006082E0LogK) = q11EdgeS000G006082E0LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G006082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS000G006082E0LogK]
  have hBridge8 : pow2z q11EdgeS000G006082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G006082E0LogArgument = N3.frac (144771833371932346490913010169445150158116481) (25001242765487248743070321215970812025000000) := rfl
  have hInt10 : (25001242765487248743070321215970812025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (200009942123897989944562569727766496200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (144771833371932346490913010169445150158116481 : Int) * 1 * (200009942123897989944562569727766496200000000 : Int) = (144771833371932346490913010169445150158116481 : Int) * 25001242765487248743070321215970812025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS000G006082E0LogArgument / pow2z q11EdgeS000G006082E0LogK) = N3.frac (144771833371932346490913010169445150158116481) (200009942123897989944562569727766496200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (200009942123897989944562569727766496200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((795852008539 : Int)-1) * 200009942123897989944562569727766496200000000 < (144771833371932346490913010169445150158116481 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15824173569957014165036759666651246922976255 rfl
  have hInt18 : (144771833371932346490913010169445150158116481 : Int) * 1099511627776 ≤ (795852008539 : Int) * 200009942123897989944562569727766496200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 184185768553940975779525810061115249277023744 rfl
  have hBridge19 : (rup (q11EdgeS000G006082E0LogArgument / pow2z q11EdgeS000G006082E0LogK)) = N3.frac (795852008539) 1099511627776 := root129_rup_cert (795852008539 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G006082E0LogUp = N3.frac (795852008539) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (795852008539 : Int) * 1099511627776 = (795852008539 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G006082E0LogArgument / pow2z q11EdgeS000G006082E0LogK)) = q11EdgeS000G006082E0LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G006082E0LogY_exact : logCoordinate q11EdgeS000G006082E0LogDown = q11EdgeS000G006082E0LogY := by
  have hBridge1 : q11EdgeS000G006082E0LogDown = N3.frac (397926004269) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((397926004269 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-151829809619 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS000G006082E0LogDown - (1 : Rat)) = N3.frac (-151829809619) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((397926004269 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (947681818157 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS000G006082E0LogDown + (1 : Rat)) = N3.frac (947681818157) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (947681818157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (947681818157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-151829809619 : Int) * 549755813888 * (947681818157 : Int) = (-151829809619 : Int) * 549755813888 * (947681818157 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G006082E0LogDown - (1 : Rat)) / (q11EdgeS000G006082E0LogDown + (1 : Rat))) = N3.frac (-151829809619) (947681818157) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G006082E0LogDown = ((q11EdgeS000G006082E0LogDown - (1 : Rat)) / (q11EdgeS000G006082E0LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G006082E0LogDown = N3.frac (-151829809619) (947681818157) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G006082E0LogY = N3.frac (-151829809619) (947681818157) := rfl
  have hInt23 : (947681818157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (947681818157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-151829809619 : Int) * 947681818157 = (-151829809619 : Int) * 947681818157 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G006082E0LogDown = q11EdgeS000G006082E0LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G006082E0LogH0 : Rat := ((2042144709882771685604837589450104653897666220432615587642793154084775755456680343359162187161052034356522866486090438315212 : Rat) / 2024551011859721219426243353337698415848277037782630671523524783827286724899142915938644807389764771659159425785851315832785)
def q11EdgeS000G006082E0LogH1 : Rat := ((763208218878087428361206386841034685076262975215149798805013909962650664456666367780982417263978307 : Rat) / 2254258038397762146439266707738411585807313008460834834898779444606478364562230106884908053339159465)
def q11EdgeS000G006082E0LogH2 : Rat := ((511397010388923309418669425131050258648752289884006501883641550160174120032 : Rat) / 2510027790810257002062153041293883320045642035535550119508379740881930510785)
def q11EdgeS000G006082E0LogH3 : Rat := ((81479556115591489167703049436856268163943609476575 : Rat) / 558963472976481562057212680129167498866677830156293)
def q11EdgeS000G006082E0LogH4 : Rat := ((10086579732919405427969588 : Rat) / 88911982018070364272788251)
def q11EdgeS000G006082E0LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G006082E0LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G006082E0LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G006082E0LogP1 : Rat := ((23052291088941784925161 : Rat) / 898100828465357214876649)
def q11EdgeS000G006082E0LogP2 : Rat := ((531408124449304824219090293375596510370875921 : Rat) / 806585098090160984209542106968495669360285469201)
def q11EdgeS000G006082E0LogP3 : Rat := ((12250174771833976667855577647665221084920680262005460187613001948281 : Rat) / 724394744822584993380130747848162574327746619202178966669085062303587449)
def q11EdgeS000G006082E0LogP4 : Rat := ((282394594730727843686707900645218365372729503456570516976424034999849209278820368777598241 : Rat) / 650579520461114616576988948842254425918416452658249591601379349092778748791408400255384719578401)
def q11EdgeS000G006082E0LogP5 : Rat := ((6509842399676484203036903049316501880435324532611624532822315443280384598205732326531640252840348988453510241801 : Rat) / 584286006308721852648266480039739802553615306719373931175620428232983181789074434614327505740191853292686702968499658249)
def q11EdgeS000G006082E0LogP6 : Rat := ((150066781940477622314029605024647529256916227699178815468228411895179875296291015650579319224597442903556492239157728565690301798854961 : Rat) / 524747746326578028072329086882186304061088506619762054161947357466103677070006740256995081431399982906056736534014459656590966365339015190327601)
theorem q11EdgeS000G006082E0LogH6_exact : hsum (q11EdgeS000G006082E0LogY ^ 2) 6 0 = q11EdgeS000G006082E0LogH6 := by
  have hBridge1 : q11EdgeS000G006082E0LogY = N3.frac (-151829809619) (947681818157) := rfl
  have hInt2 : (947681818157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (947681818157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (898100828465357214876649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-151829809619 : Int) * (-151829809619 : Int) * (898100828465357214876649 : Int) = (23052291088941784925161 : Int) * 947681818157 * 947681818157 := rfl
  have hBridge6 : (q11EdgeS000G006082E0LogY * q11EdgeS000G006082E0LogY) = N3.frac (23052291088941784925161) (898100828465357214876649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G006082E0LogY ^ 2) = (q11EdgeS000G006082E0LogY * q11EdgeS000G006082E0LogY) := pow_two q11EdgeS000G006082E0LogY
  have hBridge8 : (q11EdgeS000G006082E0LogY ^ 2) = N3.frac (23052291088941784925161) (898100828465357214876649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G006082E0LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G006082E0LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G006082E0LogH5_exact : hsum (q11EdgeS000G006082E0LogY ^ 2) 5 1 = q11EdgeS000G006082E0LogH5 := by
  have hBridge1 : q11EdgeS000G006082E0LogY = N3.frac (-151829809619) (947681818157) := rfl
  have hInt2 : (947681818157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (947681818157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (898100828465357214876649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-151829809619 : Int) * (-151829809619 : Int) * (898100828465357214876649 : Int) = (23052291088941784925161 : Int) * 947681818157 * 947681818157 := rfl
  have hBridge6 : (q11EdgeS000G006082E0LogY * q11EdgeS000G006082E0LogY) = N3.frac (23052291088941784925161) (898100828465357214876649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G006082E0LogY ^ 2) = (q11EdgeS000G006082E0LogY * q11EdgeS000G006082E0LogY) := pow_two q11EdgeS000G006082E0LogY
  have hBridge8 : (q11EdgeS000G006082E0LogY ^ 2) = N3.frac (23052291088941784925161) (898100828465357214876649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G006082E0LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G006082E0LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (898100828465357214876649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (23052291088941784925161 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 898100828465357214876649 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G006082E0LogY ^ 2) * q11EdgeS000G006082E0LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G006082E0LogY ^ 2) * q11EdgeS000G006082E0LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G006082E0LogY ^ 2) * q11EdgeS000G006082E0LogH6)) = q11EdgeS000G006082E0LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G006082E0LogY ^ 2) 5 0 q11EdgeS000G006082E0LogH6 q11EdgeS000G006082E0LogH5 q11EdgeS000G006082E0LogH6_exact hBridge32
theorem q11EdgeS000G006082E0LogH4_exact : hsum (q11EdgeS000G006082E0LogY ^ 2) 4 2 = q11EdgeS000G006082E0LogH4 := by
  have hBridge1 : q11EdgeS000G006082E0LogY = N3.frac (-151829809619) (947681818157) := rfl
  have hInt2 : (947681818157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (947681818157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (898100828465357214876649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-151829809619 : Int) * (-151829809619 : Int) * (898100828465357214876649 : Int) = (23052291088941784925161 : Int) * 947681818157 * 947681818157 := rfl
  have hBridge6 : (q11EdgeS000G006082E0LogY * q11EdgeS000G006082E0LogY) = N3.frac (23052291088941784925161) (898100828465357214876649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G006082E0LogY ^ 2) = (q11EdgeS000G006082E0LogY * q11EdgeS000G006082E0LogY) := pow_two q11EdgeS000G006082E0LogY
  have hBridge8 : (q11EdgeS000G006082E0LogY ^ 2) = N3.frac (23052291088941784925161) (898100828465357214876649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G006082E0LogH4 = N3.frac (10086579732919405427969588) (88911982018070364272788251) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G006082E0LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (898100828465357214876649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9879109113118929363643139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (23052291088941784925161 : Int) * (1 : Int) * (9879109113118929363643139 : Int) = (23052291088941784925161 : Int) * 898100828465357214876649 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G006082E0LogY ^ 2) * q11EdgeS000G006082E0LogH5) = N3.frac (23052291088941784925161) (9879109113118929363643139) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9879109113118929363643139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (88911982018070364272788251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9879109113118929363643139 + (23052291088941784925161 : Int) * 9) * (88911982018070364272788251 : Int) = (10086579732919405427969588 : Int) * 9 * 9879109113118929363643139 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G006082E0LogY ^ 2) * q11EdgeS000G006082E0LogH5)) = N3.frac (10086579732919405427969588) (88911982018070364272788251) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (88911982018070364272788251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (88911982018070364272788251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10086579732919405427969588 : Int) * 88911982018070364272788251 = (10086579732919405427969588 : Int) * 88911982018070364272788251 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G006082E0LogY ^ 2) * q11EdgeS000G006082E0LogH5)) = q11EdgeS000G006082E0LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G006082E0LogY ^ 2) 4 1 q11EdgeS000G006082E0LogH5 q11EdgeS000G006082E0LogH4 q11EdgeS000G006082E0LogH5_exact hBridge32
theorem q11EdgeS000G006082E0LogH3_exact : hsum (q11EdgeS000G006082E0LogY ^ 2) 3 3 = q11EdgeS000G006082E0LogH3 := by
  have hBridge1 : q11EdgeS000G006082E0LogY = N3.frac (-151829809619) (947681818157) := rfl
  have hInt2 : (947681818157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (947681818157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (898100828465357214876649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-151829809619 : Int) * (-151829809619 : Int) * (898100828465357214876649 : Int) = (23052291088941784925161 : Int) * 947681818157 * 947681818157 := rfl
  have hBridge6 : (q11EdgeS000G006082E0LogY * q11EdgeS000G006082E0LogY) = N3.frac (23052291088941784925161) (898100828465357214876649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G006082E0LogY ^ 2) = (q11EdgeS000G006082E0LogY * q11EdgeS000G006082E0LogY) := pow_two q11EdgeS000G006082E0LogY
  have hBridge8 : (q11EdgeS000G006082E0LogY ^ 2) = N3.frac (23052291088941784925161) (898100828465357214876649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G006082E0LogH3 = N3.frac (81479556115591489167703049436856268163943609476575) (558963472976481562057212680129167498866677830156293) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G006082E0LogH4 = N3.frac (10086579732919405427969588) (88911982018070364272788251) := rfl
  have hInt19 : (898100828465357214876649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (88911982018070364272788251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (79851924710925937436744668589881071266668261450899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (23052291088941784925161 : Int) * (10086579732919405427969588 : Int) * (79851924710925937436744668589881071266668261450899 : Int) = (232518772095078818708340120996456699610764003668 : Int) * 898100828465357214876649 * 88911982018070364272788251 := rfl
  have hBridge23 : ((q11EdgeS000G006082E0LogY ^ 2) * q11EdgeS000G006082E0LogH4) = N3.frac (232518772095078818708340120996456699610764003668) (79851924710925937436744668589881071266668261450899) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (79851924710925937436744668589881071266668261450899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (558963472976481562057212680129167498866677830156293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 79851924710925937436744668589881071266668261450899 + (232518772095078818708340120996456699610764003668 : Int) * 7) * (558963472976481562057212680129167498866677830156293 : Int) = (81479556115591489167703049436856268163943609476575 : Int) * 7 * 79851924710925937436744668589881071266668261450899 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G006082E0LogY ^ 2) * q11EdgeS000G006082E0LogH4)) = N3.frac (81479556115591489167703049436856268163943609476575) (558963472976481562057212680129167498866677830156293) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (558963472976481562057212680129167498866677830156293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (558963472976481562057212680129167498866677830156293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (81479556115591489167703049436856268163943609476575 : Int) * 558963472976481562057212680129167498866677830156293 = (81479556115591489167703049436856268163943609476575 : Int) * 558963472976481562057212680129167498866677830156293 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G006082E0LogY ^ 2) * q11EdgeS000G006082E0LogH4)) = q11EdgeS000G006082E0LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G006082E0LogY ^ 2) 3 2 q11EdgeS000G006082E0LogH4 q11EdgeS000G006082E0LogH3 q11EdgeS000G006082E0LogH4_exact hBridge32
theorem q11EdgeS000G006082E0LogH2_exact : hsum (q11EdgeS000G006082E0LogY ^ 2) 2 4 = q11EdgeS000G006082E0LogH2 := by
  have hBridge1 : q11EdgeS000G006082E0LogY = N3.frac (-151829809619) (947681818157) := rfl
  have hInt2 : (947681818157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (947681818157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (898100828465357214876649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-151829809619 : Int) * (-151829809619 : Int) * (898100828465357214876649 : Int) = (23052291088941784925161 : Int) * 947681818157 * 947681818157 := rfl
  have hBridge6 : (q11EdgeS000G006082E0LogY * q11EdgeS000G006082E0LogY) = N3.frac (23052291088941784925161) (898100828465357214876649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G006082E0LogY ^ 2) = (q11EdgeS000G006082E0LogY * q11EdgeS000G006082E0LogY) := pow_two q11EdgeS000G006082E0LogY
  have hBridge8 : (q11EdgeS000G006082E0LogY ^ 2) = N3.frac (23052291088941784925161) (898100828465357214876649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G006082E0LogH2 = N3.frac (511397010388923309418669425131050258648752289884006501883641550160174120032) (2510027790810257002062153041293883320045642035535550119508379740881930510785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G006082E0LogH3 = N3.frac (81479556115591489167703049436856268163943609476575) (558963472976481562057212680129167498866677830156293) := rfl
  have hInt19 : (898100828465357214876649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (558963472976481562057212680129167498866677830156293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (502005558162051400412430608258776664009128407107110023901675948176386102157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (23052291088941784925161 : Int) * (81479556115591489167703049436856268163943609476575 : Int) * (502005558162051400412430608258776664009128407107110023901675948176386102157 : Int) = (1878290445374381801247763374454718927924776555379295596393120396757603575 : Int) * 898100828465357214876649 * 558963472976481562057212680129167498866677830156293 := rfl
  have hBridge23 : ((q11EdgeS000G006082E0LogY ^ 2) * q11EdgeS000G006082E0LogH3) = N3.frac (1878290445374381801247763374454718927924776555379295596393120396757603575) (502005558162051400412430608258776664009128407107110023901675948176386102157) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (502005558162051400412430608258776664009128407107110023901675948176386102157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2510027790810257002062153041293883320045642035535550119508379740881930510785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 502005558162051400412430608258776664009128407107110023901675948176386102157 + (1878290445374381801247763374454718927924776555379295596393120396757603575 : Int) * 5) * (2510027790810257002062153041293883320045642035535550119508379740881930510785 : Int) = (511397010388923309418669425131050258648752289884006501883641550160174120032 : Int) * 5 * 502005558162051400412430608258776664009128407107110023901675948176386102157 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G006082E0LogY ^ 2) * q11EdgeS000G006082E0LogH3)) = N3.frac (511397010388923309418669425131050258648752289884006501883641550160174120032) (2510027790810257002062153041293883320045642035535550119508379740881930510785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2510027790810257002062153041293883320045642035535550119508379740881930510785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2510027790810257002062153041293883320045642035535550119508379740881930510785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (511397010388923309418669425131050258648752289884006501883641550160174120032 : Int) * 2510027790810257002062153041293883320045642035535550119508379740881930510785 = (511397010388923309418669425131050258648752289884006501883641550160174120032 : Int) * 2510027790810257002062153041293883320045642035535550119508379740881930510785 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G006082E0LogY ^ 2) * q11EdgeS000G006082E0LogH3)) = q11EdgeS000G006082E0LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G006082E0LogY ^ 2) 2 3 q11EdgeS000G006082E0LogH3 q11EdgeS000G006082E0LogH2 q11EdgeS000G006082E0LogH3_exact hBridge32
theorem q11EdgeS000G006082E0LogH1_exact : hsum (q11EdgeS000G006082E0LogY ^ 2) 1 5 = q11EdgeS000G006082E0LogH1 := by
  have hBridge1 : q11EdgeS000G006082E0LogY = N3.frac (-151829809619) (947681818157) := rfl
  have hInt2 : (947681818157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (947681818157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (898100828465357214876649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-151829809619 : Int) * (-151829809619 : Int) * (898100828465357214876649 : Int) = (23052291088941784925161 : Int) * 947681818157 * 947681818157 := rfl
  have hBridge6 : (q11EdgeS000G006082E0LogY * q11EdgeS000G006082E0LogY) = N3.frac (23052291088941784925161) (898100828465357214876649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G006082E0LogY ^ 2) = (q11EdgeS000G006082E0LogY * q11EdgeS000G006082E0LogY) := pow_two q11EdgeS000G006082E0LogY
  have hBridge8 : (q11EdgeS000G006082E0LogY ^ 2) = N3.frac (23052291088941784925161) (898100828465357214876649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G006082E0LogH1 = N3.frac (763208218878087428361206386841034685076262975215149798805013909962650664456666367780982417263978307) (2254258038397762146439266707738411585807313008460834834898779444606478364562230106884908053339159465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G006082E0LogH2 = N3.frac (511397010388923309418669425131050258648752289884006501883641550160174120032) (2510027790810257002062153041293883320045642035535550119508379740881930510785) := rfl
  have hInt19 : (898100828465357214876649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2510027790810257002062153041293883320045642035535550119508379740881930510785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2254258038397762146439266707738411585807313008460834834898779444606478364562230106884908053339159465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (23052291088941784925161 : Int) * (511397010388923309418669425131050258648752289884006501883641550160174120032 : Int) * (2254258038397762146439266707738411585807313008460834834898779444606478364562230106884908053339159465 : Int) = (11788872745500046214784150928230823140491972394871520505420761760491209602589665486013066150925152 : Int) * 898100828465357214876649 * 2510027790810257002062153041293883320045642035535550119508379740881930510785 := rfl
  have hBridge23 : ((q11EdgeS000G006082E0LogY ^ 2) * q11EdgeS000G006082E0LogH2) = N3.frac (11788872745500046214784150928230823140491972394871520505420761760491209602589665486013066150925152) (2254258038397762146439266707738411585807313008460834834898779444606478364562230106884908053339159465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2254258038397762146439266707738411585807313008460834834898779444606478364562230106884908053339159465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2254258038397762146439266707738411585807313008460834834898779444606478364562230106884908053339159465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2254258038397762146439266707738411585807313008460834834898779444606478364562230106884908053339159465 + (11788872745500046214784150928230823140491972394871520505420761760491209602589665486013066150925152 : Int) * 3) * (2254258038397762146439266707738411585807313008460834834898779444606478364562230106884908053339159465 : Int) = (763208218878087428361206386841034685076262975215149798805013909962650664456666367780982417263978307 : Int) * 3 * 2254258038397762146439266707738411585807313008460834834898779444606478364562230106884908053339159465 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G006082E0LogY ^ 2) * q11EdgeS000G006082E0LogH2)) = N3.frac (763208218878087428361206386841034685076262975215149798805013909962650664456666367780982417263978307) (2254258038397762146439266707738411585807313008460834834898779444606478364562230106884908053339159465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2254258038397762146439266707738411585807313008460834834898779444606478364562230106884908053339159465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2254258038397762146439266707738411585807313008460834834898779444606478364562230106884908053339159465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (763208218878087428361206386841034685076262975215149798805013909962650664456666367780982417263978307 : Int) * 2254258038397762146439266707738411585807313008460834834898779444606478364562230106884908053339159465 = (763208218878087428361206386841034685076262975215149798805013909962650664456666367780982417263978307 : Int) * 2254258038397762146439266707738411585807313008460834834898779444606478364562230106884908053339159465 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G006082E0LogY ^ 2) * q11EdgeS000G006082E0LogH2)) = q11EdgeS000G006082E0LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G006082E0LogY ^ 2) 1 4 q11EdgeS000G006082E0LogH2 q11EdgeS000G006082E0LogH1 q11EdgeS000G006082E0LogH2_exact hBridge32
theorem q11EdgeS000G006082E0LogH0_exact : hsum (q11EdgeS000G006082E0LogY ^ 2) 0 6 = q11EdgeS000G006082E0LogH0 := by
  have hBridge1 : q11EdgeS000G006082E0LogY = N3.frac (-151829809619) (947681818157) := rfl
  have hInt2 : (947681818157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (947681818157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (898100828465357214876649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-151829809619 : Int) * (-151829809619 : Int) * (898100828465357214876649 : Int) = (23052291088941784925161 : Int) * 947681818157 * 947681818157 := rfl
  have hBridge6 : (q11EdgeS000G006082E0LogY * q11EdgeS000G006082E0LogY) = N3.frac (23052291088941784925161) (898100828465357214876649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G006082E0LogY ^ 2) = (q11EdgeS000G006082E0LogY * q11EdgeS000G006082E0LogY) := pow_two q11EdgeS000G006082E0LogY
  have hBridge8 : (q11EdgeS000G006082E0LogY ^ 2) = N3.frac (23052291088941784925161) (898100828465357214876649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G006082E0LogH0 = N3.frac (2042144709882771685604837589450104653897666220432615587642793154084775755456680343359162187161052034356522866486090438315212) (2024551011859721219426243353337698415848277037782630671523524783827286724899142915938644807389764771659159425785851315832785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G006082E0LogH1 = N3.frac (763208218878087428361206386841034685076262975215149798805013909962650664456666367780982417263978307) (2254258038397762146439266707738411585807313008460834834898779444606478364562230106884908053339159465) := rfl
  have hInt19 : (898100828465357214876649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2254258038397762146439266707738411585807313008460834834898779444606478364562230106884908053339159465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2024551011859721219426243353337698415848277037782630671523524783827286724899142915938644807389764771659159425785851315832785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (23052291088941784925161 : Int) * (763208218878087428361206386841034685076262975215149798805013909962650664456666367780982417263978307 : Int) * (2024551011859721219426243353337698415848277037782630671523524783827286724899142915938644807389764771659159425785851315832785 : Int) = (17593698023050466178594236112406238049389182649984916119268370257489030557537427420517379771287262697363440700239122482427 : Int) * 898100828465357214876649 * 2254258038397762146439266707738411585807313008460834834898779444606478364562230106884908053339159465 := rfl
  have hBridge23 : ((q11EdgeS000G006082E0LogY ^ 2) * q11EdgeS000G006082E0LogH1) = N3.frac (17593698023050466178594236112406238049389182649984916119268370257489030557537427420517379771287262697363440700239122482427) (2024551011859721219426243353337698415848277037782630671523524783827286724899142915938644807389764771659159425785851315832785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2024551011859721219426243353337698415848277037782630671523524783827286724899142915938644807389764771659159425785851315832785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2024551011859721219426243353337698415848277037782630671523524783827286724899142915938644807389764771659159425785851315832785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2024551011859721219426243353337698415848277037782630671523524783827286724899142915938644807389764771659159425785851315832785 + (17593698023050466178594236112406238049389182649984916119268370257489030557537427420517379771287262697363440700239122482427 : Int) * 1) * (2024551011859721219426243353337698415848277037782630671523524783827286724899142915938644807389764771659159425785851315832785 : Int) = (2042144709882771685604837589450104653897666220432615587642793154084775755456680343359162187161052034356522866486090438315212 : Int) * 1 * 2024551011859721219426243353337698415848277037782630671523524783827286724899142915938644807389764771659159425785851315832785 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G006082E0LogY ^ 2) * q11EdgeS000G006082E0LogH1)) = N3.frac (2042144709882771685604837589450104653897666220432615587642793154084775755456680343359162187161052034356522866486090438315212) (2024551011859721219426243353337698415848277037782630671523524783827286724899142915938644807389764771659159425785851315832785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2024551011859721219426243353337698415848277037782630671523524783827286724899142915938644807389764771659159425785851315832785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2024551011859721219426243353337698415848277037782630671523524783827286724899142915938644807389764771659159425785851315832785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2042144709882771685604837589450104653897666220432615587642793154084775755456680343359162187161052034356522866486090438315212 : Int) * 2024551011859721219426243353337698415848277037782630671523524783827286724899142915938644807389764771659159425785851315832785 = (2042144709882771685604837589450104653897666220432615587642793154084775755456680343359162187161052034356522866486090438315212 : Int) * 2024551011859721219426243353337698415848277037782630671523524783827286724899142915938644807389764771659159425785851315832785 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G006082E0LogY ^ 2) * q11EdgeS000G006082E0LogH1)) = q11EdgeS000G006082E0LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G006082E0LogY ^ 2) 0 5 q11EdgeS000G006082E0LogH1 q11EdgeS000G006082E0LogH0 q11EdgeS000G006082E0LogH1_exact hBridge32
theorem q11EdgeS000G006082E0LogP0_exact : (q11EdgeS000G006082E0LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G006082E0LogP0 := by
  have hBridge1 : q11EdgeS000G006082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G006082E0LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G006082E0LogP1_exact : (q11EdgeS000G006082E0LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G006082E0LogP1 := by
  have hBridge1 : q11EdgeS000G006082E0LogP1 = N3.frac (23052291088941784925161) (898100828465357214876649) := rfl
  have hBridge2 : q11EdgeS000G006082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G006082E0LogY = N3.frac (-151829809619) (947681818157) := rfl
  have hInt4 : (947681818157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (947681818157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (898100828465357214876649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-151829809619 : Int) * (-151829809619 : Int) * (898100828465357214876649 : Int) = (23052291088941784925161 : Int) * 947681818157 * 947681818157 := rfl
  have hBridge8 : (q11EdgeS000G006082E0LogY * q11EdgeS000G006082E0LogY) = N3.frac (23052291088941784925161) (898100828465357214876649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G006082E0LogY ^ 2) = (q11EdgeS000G006082E0LogY * q11EdgeS000G006082E0LogY) := pow_two q11EdgeS000G006082E0LogY
  have hBridge10 : (q11EdgeS000G006082E0LogY ^ 2) = N3.frac (23052291088941784925161) (898100828465357214876649) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (898100828465357214876649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (898100828465357214876649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (23052291088941784925161 : Int) * (898100828465357214876649 : Int) = (23052291088941784925161 : Int) * 1 * 898100828465357214876649 := rfl
  have hBridge15 : (q11EdgeS000G006082E0LogP0 * (q11EdgeS000G006082E0LogY ^ 2)) = N3.frac (23052291088941784925161) (898100828465357214876649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (898100828465357214876649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (898100828465357214876649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (23052291088941784925161 : Int) * 898100828465357214876649 = (23052291088941784925161 : Int) * 898100828465357214876649 := rfl
  have hBridge19 : (q11EdgeS000G006082E0LogP0 * (q11EdgeS000G006082E0LogY ^ 2)) = q11EdgeS000G006082E0LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G006082E0LogY ^ 2) 0 q11EdgeS000G006082E0LogP0 q11EdgeS000G006082E0LogP1 q11EdgeS000G006082E0LogP0_exact hBridge19
theorem q11EdgeS000G006082E0LogP2_exact : (q11EdgeS000G006082E0LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G006082E0LogP2 := by
  have hBridge1 : q11EdgeS000G006082E0LogP2 = N3.frac (531408124449304824219090293375596510370875921) (806585098090160984209542106968495669360285469201) := rfl
  have hBridge2 : q11EdgeS000G006082E0LogP1 = N3.frac (23052291088941784925161) (898100828465357214876649) := rfl
  have hBridge3 : q11EdgeS000G006082E0LogY = N3.frac (-151829809619) (947681818157) := rfl
  have hInt4 : (947681818157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (947681818157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (898100828465357214876649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-151829809619 : Int) * (-151829809619 : Int) * (898100828465357214876649 : Int) = (23052291088941784925161 : Int) * 947681818157 * 947681818157 := rfl
  have hBridge8 : (q11EdgeS000G006082E0LogY * q11EdgeS000G006082E0LogY) = N3.frac (23052291088941784925161) (898100828465357214876649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G006082E0LogY ^ 2) = (q11EdgeS000G006082E0LogY * q11EdgeS000G006082E0LogY) := pow_two q11EdgeS000G006082E0LogY
  have hBridge10 : (q11EdgeS000G006082E0LogY ^ 2) = N3.frac (23052291088941784925161) (898100828465357214876649) := hBridge9.trans hBridge8
  have hInt11 : (898100828465357214876649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (898100828465357214876649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (806585098090160984209542106968495669360285469201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (23052291088941784925161 : Int) * (23052291088941784925161 : Int) * (806585098090160984209542106968495669360285469201 : Int) = (531408124449304824219090293375596510370875921 : Int) * 898100828465357214876649 * 898100828465357214876649 := rfl
  have hBridge15 : (q11EdgeS000G006082E0LogP1 * (q11EdgeS000G006082E0LogY ^ 2)) = N3.frac (531408124449304824219090293375596510370875921) (806585098090160984209542106968495669360285469201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (806585098090160984209542106968495669360285469201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (806585098090160984209542106968495669360285469201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (531408124449304824219090293375596510370875921 : Int) * 806585098090160984209542106968495669360285469201 = (531408124449304824219090293375596510370875921 : Int) * 806585098090160984209542106968495669360285469201 := rfl
  have hBridge19 : (q11EdgeS000G006082E0LogP1 * (q11EdgeS000G006082E0LogY ^ 2)) = q11EdgeS000G006082E0LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G006082E0LogY ^ 2) 1 q11EdgeS000G006082E0LogP1 q11EdgeS000G006082E0LogP2 q11EdgeS000G006082E0LogP1_exact hBridge19
theorem q11EdgeS000G006082E0LogP3_exact : (q11EdgeS000G006082E0LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G006082E0LogP3 := by
  have hBridge1 : q11EdgeS000G006082E0LogP3 = N3.frac (12250174771833976667855577647665221084920680262005460187613001948281) (724394744822584993380130747848162574327746619202178966669085062303587449) := rfl
  have hBridge2 : q11EdgeS000G006082E0LogP2 = N3.frac (531408124449304824219090293375596510370875921) (806585098090160984209542106968495669360285469201) := rfl
  have hBridge3 : q11EdgeS000G006082E0LogY = N3.frac (-151829809619) (947681818157) := rfl
  have hInt4 : (947681818157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (947681818157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (898100828465357214876649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-151829809619 : Int) * (-151829809619 : Int) * (898100828465357214876649 : Int) = (23052291088941784925161 : Int) * 947681818157 * 947681818157 := rfl
  have hBridge8 : (q11EdgeS000G006082E0LogY * q11EdgeS000G006082E0LogY) = N3.frac (23052291088941784925161) (898100828465357214876649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G006082E0LogY ^ 2) = (q11EdgeS000G006082E0LogY * q11EdgeS000G006082E0LogY) := pow_two q11EdgeS000G006082E0LogY
  have hBridge10 : (q11EdgeS000G006082E0LogY ^ 2) = N3.frac (23052291088941784925161) (898100828465357214876649) := hBridge9.trans hBridge8
  have hInt11 : (806585098090160984209542106968495669360285469201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (898100828465357214876649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (724394744822584993380130747848162574327746619202178966669085062303587449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (531408124449304824219090293375596510370875921 : Int) * (23052291088941784925161 : Int) * (724394744822584993380130747848162574327746619202178966669085062303587449 : Int) = (12250174771833976667855577647665221084920680262005460187613001948281 : Int) * 806585098090160984209542106968495669360285469201 * 898100828465357214876649 := rfl
  have hBridge15 : (q11EdgeS000G006082E0LogP2 * (q11EdgeS000G006082E0LogY ^ 2)) = N3.frac (12250174771833976667855577647665221084920680262005460187613001948281) (724394744822584993380130747848162574327746619202178966669085062303587449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (724394744822584993380130747848162574327746619202178966669085062303587449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (724394744822584993380130747848162574327746619202178966669085062303587449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (12250174771833976667855577647665221084920680262005460187613001948281 : Int) * 724394744822584993380130747848162574327746619202178966669085062303587449 = (12250174771833976667855577647665221084920680262005460187613001948281 : Int) * 724394744822584993380130747848162574327746619202178966669085062303587449 := rfl
  have hBridge19 : (q11EdgeS000G006082E0LogP2 * (q11EdgeS000G006082E0LogY ^ 2)) = q11EdgeS000G006082E0LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G006082E0LogY ^ 2) 2 q11EdgeS000G006082E0LogP2 q11EdgeS000G006082E0LogP3 q11EdgeS000G006082E0LogP2_exact hBridge19
theorem q11EdgeS000G006082E0LogP4_exact : (q11EdgeS000G006082E0LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G006082E0LogP4 := by
  have hBridge1 : q11EdgeS000G006082E0LogP4 = N3.frac (282394594730727843686707900645218365372729503456570516976424034999849209278820368777598241) (650579520461114616576988948842254425918416452658249591601379349092778748791408400255384719578401) := rfl
  have hBridge2 : q11EdgeS000G006082E0LogP3 = N3.frac (12250174771833976667855577647665221084920680262005460187613001948281) (724394744822584993380130747848162574327746619202178966669085062303587449) := rfl
  have hBridge3 : q11EdgeS000G006082E0LogY = N3.frac (-151829809619) (947681818157) := rfl
  have hInt4 : (947681818157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (947681818157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (898100828465357214876649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-151829809619 : Int) * (-151829809619 : Int) * (898100828465357214876649 : Int) = (23052291088941784925161 : Int) * 947681818157 * 947681818157 := rfl
  have hBridge8 : (q11EdgeS000G006082E0LogY * q11EdgeS000G006082E0LogY) = N3.frac (23052291088941784925161) (898100828465357214876649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G006082E0LogY ^ 2) = (q11EdgeS000G006082E0LogY * q11EdgeS000G006082E0LogY) := pow_two q11EdgeS000G006082E0LogY
  have hBridge10 : (q11EdgeS000G006082E0LogY ^ 2) = N3.frac (23052291088941784925161) (898100828465357214876649) := hBridge9.trans hBridge8
  have hInt11 : (724394744822584993380130747848162574327746619202178966669085062303587449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (898100828465357214876649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (650579520461114616576988948842254425918416452658249591601379349092778748791408400255384719578401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (12250174771833976667855577647665221084920680262005460187613001948281 : Int) * (23052291088941784925161 : Int) * (650579520461114616576988948842254425918416452658249591601379349092778748791408400255384719578401 : Int) = (282394594730727843686707900645218365372729503456570516976424034999849209278820368777598241 : Int) * 724394744822584993380130747848162574327746619202178966669085062303587449 * 898100828465357214876649 := rfl
  have hBridge15 : (q11EdgeS000G006082E0LogP3 * (q11EdgeS000G006082E0LogY ^ 2)) = N3.frac (282394594730727843686707900645218365372729503456570516976424034999849209278820368777598241) (650579520461114616576988948842254425918416452658249591601379349092778748791408400255384719578401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (650579520461114616576988948842254425918416452658249591601379349092778748791408400255384719578401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (650579520461114616576988948842254425918416452658249591601379349092778748791408400255384719578401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (282394594730727843686707900645218365372729503456570516976424034999849209278820368777598241 : Int) * 650579520461114616576988948842254425918416452658249591601379349092778748791408400255384719578401 = (282394594730727843686707900645218365372729503456570516976424034999849209278820368777598241 : Int) * 650579520461114616576988948842254425918416452658249591601379349092778748791408400255384719578401 := rfl
  have hBridge19 : (q11EdgeS000G006082E0LogP3 * (q11EdgeS000G006082E0LogY ^ 2)) = q11EdgeS000G006082E0LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G006082E0LogY ^ 2) 3 q11EdgeS000G006082E0LogP3 q11EdgeS000G006082E0LogP4 q11EdgeS000G006082E0LogP3_exact hBridge19
theorem q11EdgeS000G006082E0LogP5_exact : (q11EdgeS000G006082E0LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G006082E0LogP5 := by
  have hBridge1 : q11EdgeS000G006082E0LogP5 = N3.frac (6509842399676484203036903049316501880435324532611624532822315443280384598205732326531640252840348988453510241801) (584286006308721852648266480039739802553615306719373931175620428232983181789074434614327505740191853292686702968499658249) := rfl
  have hBridge2 : q11EdgeS000G006082E0LogP4 = N3.frac (282394594730727843686707900645218365372729503456570516976424034999849209278820368777598241) (650579520461114616576988948842254425918416452658249591601379349092778748791408400255384719578401) := rfl
  have hBridge3 : q11EdgeS000G006082E0LogY = N3.frac (-151829809619) (947681818157) := rfl
  have hInt4 : (947681818157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (947681818157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (898100828465357214876649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-151829809619 : Int) * (-151829809619 : Int) * (898100828465357214876649 : Int) = (23052291088941784925161 : Int) * 947681818157 * 947681818157 := rfl
  have hBridge8 : (q11EdgeS000G006082E0LogY * q11EdgeS000G006082E0LogY) = N3.frac (23052291088941784925161) (898100828465357214876649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G006082E0LogY ^ 2) = (q11EdgeS000G006082E0LogY * q11EdgeS000G006082E0LogY) := pow_two q11EdgeS000G006082E0LogY
  have hBridge10 : (q11EdgeS000G006082E0LogY ^ 2) = N3.frac (23052291088941784925161) (898100828465357214876649) := hBridge9.trans hBridge8
  have hInt11 : (650579520461114616576988948842254425918416452658249591601379349092778748791408400255384719578401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (898100828465357214876649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (584286006308721852648266480039739802553615306719373931175620428232983181789074434614327505740191853292686702968499658249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (282394594730727843686707900645218365372729503456570516976424034999849209278820368777598241 : Int) * (23052291088941784925161 : Int) * (584286006308721852648266480039739802553615306719373931175620428232983181789074434614327505740191853292686702968499658249 : Int) = (6509842399676484203036903049316501880435324532611624532822315443280384598205732326531640252840348988453510241801 : Int) * 650579520461114616576988948842254425918416452658249591601379349092778748791408400255384719578401 * 898100828465357214876649 := rfl
  have hBridge15 : (q11EdgeS000G006082E0LogP4 * (q11EdgeS000G006082E0LogY ^ 2)) = N3.frac (6509842399676484203036903049316501880435324532611624532822315443280384598205732326531640252840348988453510241801) (584286006308721852648266480039739802553615306719373931175620428232983181789074434614327505740191853292686702968499658249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (584286006308721852648266480039739802553615306719373931175620428232983181789074434614327505740191853292686702968499658249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (584286006308721852648266480039739802553615306719373931175620428232983181789074434614327505740191853292686702968499658249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6509842399676484203036903049316501880435324532611624532822315443280384598205732326531640252840348988453510241801 : Int) * 584286006308721852648266480039739802553615306719373931175620428232983181789074434614327505740191853292686702968499658249 = (6509842399676484203036903049316501880435324532611624532822315443280384598205732326531640252840348988453510241801 : Int) * 584286006308721852648266480039739802553615306719373931175620428232983181789074434614327505740191853292686702968499658249 := rfl
  have hBridge19 : (q11EdgeS000G006082E0LogP4 * (q11EdgeS000G006082E0LogY ^ 2)) = q11EdgeS000G006082E0LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G006082E0LogY ^ 2) 4 q11EdgeS000G006082E0LogP4 q11EdgeS000G006082E0LogP5 q11EdgeS000G006082E0LogP4_exact hBridge19
theorem q11EdgeS000G006082E0LogP6_exact : (q11EdgeS000G006082E0LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G006082E0LogP6 := by
  have hBridge1 : q11EdgeS000G006082E0LogP6 = N3.frac (150066781940477622314029605024647529256916227699178815468228411895179875296291015650579319224597442903556492239157728565690301798854961) (524747746326578028072329086882186304061088506619762054161947357466103677070006740256995081431399982906056736534014459656590966365339015190327601) := rfl
  have hBridge2 : q11EdgeS000G006082E0LogP5 = N3.frac (6509842399676484203036903049316501880435324532611624532822315443280384598205732326531640252840348988453510241801) (584286006308721852648266480039739802553615306719373931175620428232983181789074434614327505740191853292686702968499658249) := rfl
  have hBridge3 : q11EdgeS000G006082E0LogY = N3.frac (-151829809619) (947681818157) := rfl
  have hInt4 : (947681818157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (947681818157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (898100828465357214876649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-151829809619 : Int) * (-151829809619 : Int) * (898100828465357214876649 : Int) = (23052291088941784925161 : Int) * 947681818157 * 947681818157 := rfl
  have hBridge8 : (q11EdgeS000G006082E0LogY * q11EdgeS000G006082E0LogY) = N3.frac (23052291088941784925161) (898100828465357214876649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G006082E0LogY ^ 2) = (q11EdgeS000G006082E0LogY * q11EdgeS000G006082E0LogY) := pow_two q11EdgeS000G006082E0LogY
  have hBridge10 : (q11EdgeS000G006082E0LogY ^ 2) = N3.frac (23052291088941784925161) (898100828465357214876649) := hBridge9.trans hBridge8
  have hInt11 : (584286006308721852648266480039739802553615306719373931175620428232983181789074434614327505740191853292686702968499658249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (898100828465357214876649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (524747746326578028072329086882186304061088506619762054161947357466103677070006740256995081431399982906056736534014459656590966365339015190327601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6509842399676484203036903049316501880435324532611624532822315443280384598205732326531640252840348988453510241801 : Int) * (23052291088941784925161 : Int) * (524747746326578028072329086882186304061088506619762054161947357466103677070006740256995081431399982906056736534014459656590966365339015190327601 : Int) = (150066781940477622314029605024647529256916227699178815468228411895179875296291015650579319224597442903556492239157728565690301798854961 : Int) * 584286006308721852648266480039739802553615306719373931175620428232983181789074434614327505740191853292686702968499658249 * 898100828465357214876649 := rfl
  have hBridge15 : (q11EdgeS000G006082E0LogP5 * (q11EdgeS000G006082E0LogY ^ 2)) = N3.frac (150066781940477622314029605024647529256916227699178815468228411895179875296291015650579319224597442903556492239157728565690301798854961) (524747746326578028072329086882186304061088506619762054161947357466103677070006740256995081431399982906056736534014459656590966365339015190327601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (524747746326578028072329086882186304061088506619762054161947357466103677070006740256995081431399982906056736534014459656590966365339015190327601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (524747746326578028072329086882186304061088506619762054161947357466103677070006740256995081431399982906056736534014459656590966365339015190327601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (150066781940477622314029605024647529256916227699178815468228411895179875296291015650579319224597442903556492239157728565690301798854961 : Int) * 524747746326578028072329086882186304061088506619762054161947357466103677070006740256995081431399982906056736534014459656590966365339015190327601 = (150066781940477622314029605024647529256916227699178815468228411895179875296291015650579319224597442903556492239157728565690301798854961 : Int) * 524747746326578028072329086882186304061088506619762054161947357466103677070006740256995081431399982906056736534014459656590966365339015190327601 := rfl
  have hBridge19 : (q11EdgeS000G006082E0LogP5 * (q11EdgeS000G006082E0LogY ^ 2)) = q11EdgeS000G006082E0LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G006082E0LogY ^ 2) 5 q11EdgeS000G006082E0LogP5 q11EdgeS000G006082E0LogP6 q11EdgeS000G006082E0LogP5_exact hBridge19
def q11EdgeS000G006082E0LogPositive : QI := ⟨((965499525371 : Rat) / 549755813888), ((1930999050951 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G006082E0LogPositive_exact : logPos q11EdgeS000G006082E0LogArgument q11EdgeS000G006082E0LogK = q11EdgeS000G006082E0LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G006082E0LogArgument q11EdgeS000G006082E0LogK q11EdgeS000G006082E0LogDown q11EdgeS000G006082E0LogUp q11EdgeS000G006082E0LogY q11EdgeS000G006082E0LogH0 q11EdgeS000G006082E0LogP6 q11EdgeS000G006082E0LogPositive
    q11EdgeS000G006082E0LogDown_exact q11EdgeS000G006082E0LogUp_exact q11EdgeS000G006082E0LogY_exact q11EdgeS000G006082E0LogH0_exact q11EdgeS000G006082E0LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G006082E0LogDown = N3.frac (397926004269) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G006082E0LogUp = N3.frac (795852008539) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G006082E0LogY = N3.frac (-151829809619) (947681818157) := rfl
  have hBridge7 : q11EdgeS000G006082E0LogH0 = N3.frac (2042144709882771685604837589450104653897666220432615587642793154084775755456680343359162187161052034356522866486090438315212) (2024551011859721219426243353337698415848277037782630671523524783827286724899142915938644807389764771659159425785851315832785) := rfl
  have hBridge8 : q11EdgeS000G006082E0LogP6 = N3.frac (150066781940477622314029605024647529256916227699178815468228411895179875296291015650579319224597442903556492239157728565690301798854961) (524747746326578028072329086882186304061088506619762054161947357466103677070006740256995081431399982906056736534014459656590966365339015190327601) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (397926004269 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 397926004268 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G006082E0LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (947681818157 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 947681818156 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-151829809619 : Int) * 1 < (0 : Int) * 947681818157 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 151829809618 rfl
  have hBridge16 : q11EdgeS000G006082E0LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G006082E0LogY) = N3.frac (151829809619) (947681818157) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-151829809619) (947681818157))
  have hInt18 : (947681818157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2024551011859721219426243353337698415848277037782630671523524783827286724899142915938644807389764771659159425785851315832785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1918630183870814675061015449451406609140833846621677618543847812334693472520569641027721525325759348158500150131059683514484529388877245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-151829809619 : Int) * (2042144709882771685604837589450104653897666220432615587642793154084775755456680343359162187161052034356522866486090438315212 : Int) * (1918630183870814675061015449451406609140833846621677618543847812334693472520569641027721525325759348158500150131059683514484529388877245 : Int) = (-310058442515949212833426214071624272500908548556691312490017093562088035137294676933961145816006176468103513989403266761014901071624228 : Int) * 947681818157 * 2024551011859721219426243353337698415848277037782630671523524783827286724899142915938644807389764771659159425785851315832785 := rfl
  have hBridge22 : (q11EdgeS000G006082E0LogY * q11EdgeS000G006082E0LogH0) = N3.frac (-310058442515949212833426214071624272500908548556691312490017093562088035137294676933961145816006176468103513989403266761014901071624228) (1918630183870814675061015449451406609140833846621677618543847812334693472520569641027721525325759348158500150131059683514484529388877245) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1918630183870814675061015449451406609140833846621677618543847812334693472520569641027721525325759348158500150131059683514484529388877245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1918630183870814675061015449451406609140833846621677618543847812334693472520569641027721525325759348158500150131059683514484529388877245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-310058442515949212833426214071624272500908548556691312490017093562088035137294676933961145816006176468103513989403266761014901071624228 : Int) * (1918630183870814675061015449451406609140833846621677618543847812334693472520569641027721525325759348158500150131059683514484529388877245 : Int) = (-620116885031898425666852428143248545001817097113382624980034187124176070274589353867922291632012352936207027978806533522029802143248456 : Int) * 1 * 1918630183870814675061015449451406609140833846621677618543847812334693472520569641027721525325759348158500150131059683514484529388877245 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G006082E0LogY * q11EdgeS000G006082E0LogH0)) = N3.frac (-620116885031898425666852428143248545001817097113382624980034187124176070274589353867922291632012352936207027978806533522029802143248456) (1918630183870814675061015449451406609140833846621677618543847812334693472520569641027721525325759348158500150131059683514484529388877245) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (947681818157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (524747746326578028072329086882186304061088506619762054161947357466103677070006740256995081431399982906056736534014459656590966365339015190327601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (497293898312559683535712614958145935087816388749912033754911380647198741184367178178993944208315405870310568605952749601486052853566111821257502316140051357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (151829809619 : Int) * (150066781940477622314029605024647529256916227699178815468228411895179875296291015650579319224597442903556492239157728565690301798854961 : Int) * (497293898312559683535712614958145935087816388749912033754911380647198741184367178178993944208315405870310568605952749601486052853566111821257502316140051357 : Int) = (22784610932158704785868901163622000169656323390597973955179052121251875449996026123047607464929256457961204794682768945041236457434801960823669859 : Int) * 947681818157 * 524747746326578028072329086882186304061088506619762054161947357466103677070006740256995081431399982906056736534014459656590966365339015190327601 := rfl
  have hBridge32 : ((-q11EdgeS000G006082E0LogY) * q11EdgeS000G006082E0LogP6) = N3.frac (22784610932158704785868901163622000169656323390597973955179052121251875449996026123047607464929256457961204794682768945041236457434801960823669859) (497293898312559683535712614958145935087816388749912033754911380647198741184367178178993944208315405870310568605952749601486052853566111821257502316140051357) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (947681818157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (947681818157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (898100828465357214876649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-151829809619 : Int) * (-151829809619 : Int) * (898100828465357214876649 : Int) = (23052291088941784925161 : Int) * 947681818157 * 947681818157 := rfl
  have hBridge37 : (q11EdgeS000G006082E0LogY * q11EdgeS000G006082E0LogY) = N3.frac (23052291088941784925161) (898100828465357214876649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G006082E0LogY ^ 2) = (q11EdgeS000G006082E0LogY * q11EdgeS000G006082E0LogY) := pow_two q11EdgeS000G006082E0LogY
  have hBridge39 : (q11EdgeS000G006082E0LogY ^ 2) = N3.frac (23052291088941784925161) (898100828465357214876649) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (898100828465357214876649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (898100828465357214876649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 898100828465357214876649 - (23052291088941784925161 : Int) * 1) * (898100828465357214876649 : Int) = (875048537376415429951488 : Int) * 1 * 898100828465357214876649 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G006082E0LogY ^ 2)) = N3.frac (875048537376415429951488) (898100828465357214876649) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (497293898312559683535712614958145935087816388749912033754911380647198741184367178178993944208315405870310568605952749601486052853566111821257502316140051357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (898100828465357214876649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (484529447665916128135615335544101659753579216694713898442842942300828773730533324413554300927328061030413843856699116590999980835059502251500074142619664384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (875048537376415429951488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (22784610932158704785868901163622000169656323390597973955179052121251875449996026123047607464929256457961204794682768945041236457434801960823669859 : Int) * 898100828465357214876649 * (484529447665916128135615335544101659753579216694713898442842942300828773730533324413554300927328061030413843856699116590999980835059502251500074142619664384 : Int) = (22784610932158704785868901163622000169656323390597973955179052121251875449996026123047607464929256457961204794682768945041236457434801960823669859 : Int) * 497293898312559683535712614958145935087816388749912033754911380647198741184367178178993944208315405870310568605952749601486052853566111821257502316140051357 * (875048537376415429951488 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G006082E0LogY) * q11EdgeS000G006082E0LogP6) / ((1 : Rat) - (q11EdgeS000G006082E0LogY ^ 2))) = N3.frac (22784610932158704785868901163622000169656323390597973955179052121251875449996026123047607464929256457961204794682768945041236457434801960823669859) (484529447665916128135615335544101659753579216694713898442842942300828773730533324413554300927328061030413843856699116590999980835059502251500074142619664384) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (484529447665916128135615335544101659753579216694713898442842942300828773730533324413554300927328061030413843856699116590999980835059502251500074142619664384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (242264723832958064067807667772050829876789608347356949221421471150414386865266662206777150463664030515206921928349558295499990417529751125750037071309832192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (22784610932158704785868901163622000169656323390597973955179052121251875449996026123047607464929256457961204794682768945041236457434801960823669859 : Int) * (242264723832958064067807667772050829876789608347356949221421471150414386865266662206777150463664030515206921928349558295499990417529751125750037071309832192 : Int) = (22784610932158704785868901163622000169656323390597973955179052121251875449996026123047607464929256457961204794682768945041236457434801960823669859 : Int) * 1 * 484529447665916128135615335544101659753579216694713898442842942300828773730533324413554300927328061030413843856699116590999980835059502251500074142619664384 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G006082E0LogY) * q11EdgeS000G006082E0LogP6) / ((1 : Rat) - (q11EdgeS000G006082E0LogY ^ 2)))) = N3.frac (22784610932158704785868901163622000169656323390597973955179052121251875449996026123047607464929256457961204794682768945041236457434801960823669859) (242264723832958064067807667772050829876789608347356949221421471150414386865266662206777150463664030515206921928349558295499990417529751125750037071309832192) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge61 : (q11EdgeS000G006082E0LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS000G006082E0LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS000G006082E0LogK : Rat) = N3.frac (3) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G006082E0LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((795852008539 : Int) * 549755813888 - (397926004269 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS000G006082E0LogUp - q11EdgeS000G006082E0LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (795852008538 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (397926004269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (795852008538 : Int) = (1 : Int) * 1099511627776 * (397926004269 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G006082E0LogUp - q11EdgeS000G006082E0LogDown) / q11EdgeS000G006082E0LogDown) = N3.frac (1) (795852008538) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (1918630183870814675061015449451406609140833846621677618543847812334693472520569641027721525325759348158500150131059683514484529388877245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (242264723832958064067807667772050829876789608347356949221421471150414386865266662206777150463664030515206921928349558295499990417529751125750037071309832192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (279815756027066563998317856276718708507691997641197276350741799178728616829382994848827608785531955245063994827243739831302488932246862550241292817362856181760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-620116885031898425666852428143248545001817097113382624980034187124176070274589353867922291632012352936207027978806533522029802143248456 : Int) * 242264723832958064067807667772050829876789608347356949221421471150414386865266662206777150463664030515206921928349558295499990417529751125750037071309832192 - (22784610932158704785868901163622000169656323390597973955179052121251875449996026123047607464929256457961204794682768945041236457434801960823669859 : Int) * 1918630183870814675061015449451406609140833846621677618543847812334693472520569641027721525325759348158500150131059683514484529388877245) * (279815756027066563998317856276718708507691997641197276350741799178728616829382994848827608785531955245063994827243739831302488932246862550241292817362856181760 : Int) = (-90438728901246472228616965015793764642542305336003128363833342947268205147079979941454148957242487568520674466630970188611406881030199065446188164835140504233 : Int) * 1918630183870814675061015449451406609140833846621677618543847812334693472520569641027721525325759348158500150131059683514484529388877245 * 242264723832958064067807667772050829876789608347356949221421471150414386865266662206777150463664030515206921928349558295499990417529751125750037071309832192 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G006082E0LogY * q11EdgeS000G006082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS000G006082E0LogY) * q11EdgeS000G006082E0LogP6) / ((1 : Rat) - (q11EdgeS000G006082E0LogY ^ 2))))) = N3.frac (-90438728901246472228616965015793764642542305336003128363833342947268205147079979941454148957242487568520674466630970188611406881030199065446188164835140504233) (279815756027066563998317856276718708507691997641197276350741799178728616829382994848827608785531955245063994827243739831302488932246862550241292817362856181760) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G006082E0LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (279815756027066563998317856276718708507691997641197276350741799178728616829382994848827608785531955245063994827243739831302488932246862550241292817362856181760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (26685309984881073379356179835960265017289352192039229998659305494187223132074641690142403486779399418360137446140645964746712582802473311447266847358976000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-90438728901246472228616965015793764642542305336003128363833342947268205147079979941454148957242487568520674466630970188611406881030199065446188164835140504233 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 279815756027066563998317856276718708507691997641197276350741799178728616829382994848827608785531955245063994827243739831302488932246862550241292817362856181760) * (26685309984881073379356179835960265017289352192039229998659305494187223132074641690142403486779399418360137446140645964746712582802473311447266847358976000000000000000000000 : Int) = (46865632839010778957322729574627325708833124400245779156299962352464607729960205805054462880490902785187438121166214948470385646192448720747323545652371133522946055829565351 : Int) * 279815756027066563998317856276718708507691997641197276350741799178728616829382994848827608785531955245063994827243739831302488932246862550241292817362856181760 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G006082E0LogY * q11EdgeS000G006082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS000G006082E0LogY) * q11EdgeS000G006082E0LogP6) / ((1 : Rat) - (q11EdgeS000G006082E0LogY ^ 2))))) + ((q11EdgeS000G006082E0LogK : Rat) * L2.lo)) = N3.frac (46865632839010778957322729574627325708833124400245779156299962352464607729960205805054462880490902785187438121166214948470385646192448720747323545652371133522946055829565351) (26685309984881073379356179835960265017289352192039229998659305494187223132074641690142403486779399418360137446140645964746712582802473311447266847358976000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (1918630183870814675061015449451406609140833846621677618543847812334693472520569641027721525325759348158500150131059683514484529388877245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (242264723832958064067807667772050829876789608347356949221421471150414386865266662206777150463664030515206921928349558295499990417529751125750037071309832192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (279815756027066563998317856276718708507691997641197276350741799178728616829382994848827608785531955245063994827243739831302488932246862550241292817362856181760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-620116885031898425666852428143248545001817097113382624980034187124176070274589353867922291632012352936207027978806533522029802143248456 : Int) * 242264723832958064067807667772050829876789608347356949221421471150414386865266662206777150463664030515206921928349558295499990417529751125750037071309832192 + (22784610932158704785868901163622000169656323390597973955179052121251875449996026123047607464929256457961204794682768945041236457434801960823669859 : Int) * 1918630183870814675061015449451406609140833846621677618543847812334693472520569641027721525325759348158500150131059683514484529388877245) * (279815756027066563998317856276718708507691997641197276350741799178728616829382994848827608785531955245063994827243739831302488932246862550241292817362856181760 : Int) = (-90438728848614020975330356960436602954575484944097021331552023110804594746988147651963328613002514324534092048740587112894210617984942848771795635332463129943 : Int) * 1918630183870814675061015449451406609140833846621677618543847812334693472520569641027721525325759348158500150131059683514484529388877245 * 242264723832958064067807667772050829876789608347356949221421471150414386865266662206777150463664030515206921928349558295499990417529751125750037071309832192 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G006082E0LogY * q11EdgeS000G006082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS000G006082E0LogY) * q11EdgeS000G006082E0LogP6) / ((1 : Rat) - (q11EdgeS000G006082E0LogY ^ 2))))) = N3.frac (-90438728848614020975330356960436602954575484944097021331552023110804594746988147651963328613002514324534092048740587112894210617984942848771795635332463129943) (279815756027066563998317856276718708507691997641197276350741799178728616829382994848827608785531955245063994827243739831302488932246862550241292817362856181760) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (279815756027066563998317856276718708507691997641197276350741799178728616829382994848827608785531955245063994827243739831302488932246862550241292817362856181760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (795852008538 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (279815756027066563998317856276718708507691997641197276350741799178728616829382994848827608785531955245063994827243739831302488932246862550241292817362856181760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-90438728848614020975330356960436602954575484944097021331552023110804594746988147651963328613002514324534092048740587112894210617984942848771795635332463129943 : Int) * 795852008538 + (1 : Int) * 279815756027066563998317856276718708507691997641197276350741799178728616829382994848827608785531955245063994827243739831302488932246862550241292817362856181760) * (279815756027066563998317856276718708507691997641197276350741799178728616829382994848827608785531955245063994827243739831302488932246862550241292817362856181760 : Int) = (-90438728848262428275902362689790675353084518222925474194297197064669085861826391753481813037727654643225532170481086911540653649258806469208140013639297070423 : Int) * 279815756027066563998317856276718708507691997641197276350741799178728616829382994848827608785531955245063994827243739831302488932246862550241292817362856181760 * 795852008538 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G006082E0LogY * q11EdgeS000G006082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS000G006082E0LogY) * q11EdgeS000G006082E0LogP6) / ((1 : Rat) - (q11EdgeS000G006082E0LogY ^ 2))))) + ((q11EdgeS000G006082E0LogUp - q11EdgeS000G006082E0LogDown) / q11EdgeS000G006082E0LogDown)) = N3.frac (-90438728848262428275902362689790675353084518222925474194297197064669085861826391753481813037727654643225532170481086911540653649258806469208140013639297070423) (279815756027066563998317856276718708507691997641197276350741799178728616829382994848827608785531955245063994827243739831302488932246862550241292817362856181760) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G006082E0LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (279815756027066563998317856276718708507691997641197276350741799178728616829382994848827608785531955245063994827243739831302488932246862550241292817362856181760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (26685309984881073379356179835960265017289352192039229998659305494187223132074641690142403486779399418360137446140645964746712582802473311447266847358976000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-90438728848262428275902362689790675353084518222925474194297197064669085861826391753481813037727654643225532170481086911540653649258806469208140013639297070423 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 279815756027066563998317856276718708507691997641197276350741799178728616829382994848827608785531955245063994827243739831302488932246862550241292817362856181760) * (26685309984881073379356179835960265017289352192039229998659305494187223132074641690142403486779399418360137446140645964746712582802473311447266847358976000000000000000000000 : Int) = (46865632844063731147107165761807300167666126555731677202322303305864524485093435402671471258520056791176667811957009239280583973853307238940754981999625316477803298266173529 : Int) * 279815756027066563998317856276718708507691997641197276350741799178728616829382994848827608785531955245063994827243739831302488932246862550241292817362856181760 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G006082E0LogY * q11EdgeS000G006082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS000G006082E0LogY) * q11EdgeS000G006082E0LogP6) / ((1 : Rat) - (q11EdgeS000G006082E0LogY ^ 2))))) + ((q11EdgeS000G006082E0LogUp - q11EdgeS000G006082E0LogDown) / q11EdgeS000G006082E0LogDown)) + ((q11EdgeS000G006082E0LogK : Rat) * L2.hi)) = N3.frac (46865632844063731147107165761807300167666126555731677202322303305864524485093435402671471258520056791176667811957009239280583973853307238940754981999625316477803298266173529) (26685309984881073379356179835960265017289352192039229998659305494187223132074641690142403486779399418360137446140645964746712582802473311447266847358976000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (26685309984881073379356179835960265017289352192039229998659305494187223132074641690142403486779399418360137446140645964746712582802473311447266847358976000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1930999050742 : Int) * 26685309984881073379356179835960265017289352192039229998659305494187223132074641690142403486779399418360137446140645964746712582802473311447266847358976000000000000000000000 ≤ (46865632839010778957322729574627325708833124400245779156299962352464607729960205805054462880490902785187438121166214948470385646192448720747323545652371133522946055829565351 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11734657676813107211233934272352330090270357981054689545366023736780931664637378288551051686919815080504608100782889318841871013836970435020767140728467292204373104578789376 rfl
  have hInt115 : (46865632839010778957322729574627325708833124400245779156299962352464607729960205805054462880490902785187438121166214948470385646192448720747323545652371133522946055829565351 : Int) * 1099511627776 < ((1930999050742 : Int)+1) * 26685309984881073379356179835960265017289352192039229998659305494187223132074641690142403486779399418360137446140645964746712582802473311447266847358976000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14950652308067966168122245563607934927018994210984540453293281757406291467437263401591351799859584337855529345357756645904841568965502876426499706630508707795626895421210623 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G006082E0LogY * q11EdgeS000G006082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS000G006082E0LogY) * q11EdgeS000G006082E0LogP6) / ((1 : Rat) - (q11EdgeS000G006082E0LogY ^ 2))))) + ((q11EdgeS000G006082E0LogK : Rat) * L2.lo))) = N3.frac (1930999050742) 1099511627776 := root129_rdn_cert (1930999050742 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (26685309984881073379356179835960265017289352192039229998659305494187223132074641690142403486779399418360137446140645964746712582802473311447266847358976000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1930999050951 : Int)-1) * 26685309984881073379356179835960265017289352192039229998659305494187223132074641690142403486779399418360137446140645964746712582802473311447266847358976000000000000000000000 < (46865632844063731147107165761807300167666126555731677202322303305864524485093435402671471258520056791176667811957009239280583973853307238940754981999625316477803298266173529 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16969868085738955021801268694196107821301510832096713559040713885271798816930279089195802346213926507331406668217209759309209611417631063208441178781459449382095389672341503 rfl
  have hInt119 : (46865632844063731147107165761807300167666126555731677202322303305864524485093435402671471258520056791176667811957009239280583973853307238940754981999625316477803298266173529 : Int) * 1099511627776 ≤ (1930999050951 : Int) * 26685309984881073379356179835960265017289352192039229998659305494187223132074641690142403486779399418360137446140645964746712582802473311447266847358976000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9715441899142118357554911141764157195987841359942516439618591608915424315144362600946601140565472911028730777923436205437502971384842248238825668577516550617904610327658496 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G006082E0LogY * q11EdgeS000G006082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS000G006082E0LogY) * q11EdgeS000G006082E0LogP6) / ((1 : Rat) - (q11EdgeS000G006082E0LogY ^ 2))))) + ((q11EdgeS000G006082E0LogUp - q11EdgeS000G006082E0LogDown) / q11EdgeS000G006082E0LogDown)) + ((q11EdgeS000G006082E0LogK : Rat) * L2.hi))) = N3.frac (1930999050951) 1099511627776 := root129_rup_cert (1930999050951 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G006082E0LogPositive.lo = N3.frac (965499525371) (549755813888) := rfl
  have hBridge122 : q11EdgeS000G006082E0LogPositive.hi = N3.frac (1930999050951) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1930999050742 : Int) * 549755813888 = (965499525371 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G006082E0LogY * q11EdgeS000G006082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS000G006082E0LogY) * q11EdgeS000G006082E0LogP6) / ((1 : Rat) - (q11EdgeS000G006082E0LogY ^ 2))))) + ((q11EdgeS000G006082E0LogK : Rat) * L2.lo))) = q11EdgeS000G006082E0LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1930999050951 : Int) * 1099511627776 = (1930999050951 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G006082E0LogY * q11EdgeS000G006082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS000G006082E0LogY) * q11EdgeS000G006082E0LogP6) / ((1 : Rat) - (q11EdgeS000G006082E0LogY ^ 2))))) + ((q11EdgeS000G006082E0LogUp - q11EdgeS000G006082E0LogDown) / q11EdgeS000G006082E0LogDown)) + ((q11EdgeS000G006082E0LogK : Rat) * L2.hi))) = q11EdgeS000G006082E0LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G006082E0LogValue : QI := ⟨((965499525371 : Rat) / 549755813888), ((1930999050951 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G006082E0LogValue_exact : logI q11EdgeS000G006082E0LogArgument = q11EdgeS000G006082E0LogValue := by
  refine q11LogI082_exact q11EdgeS000G006082E0LogArgument q11EdgeS000G006082E0LogK q11EdgeS000G006082E0LogPositive q11EdgeS000G006082E0LogValue q11EdgeS000G006082E0LogK_exact q11EdgeS000G006082E0LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G006082E0LogArgument = N3.frac (144771833371932346490913010169445150158116481) (25001242765487248743070321215970812025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25001242765487248743070321215970812025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25001242765487248743070321215970812024999999 rfl
  have hInt7 : (0 : Int) * 25001242765487248743070321215970812025000000 < (144771833371932346490913010169445150158116481 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 144771833371932346490913010169445150158116480 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G006082E0LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G006082E0LogPositive.lo = N3.frac (965499525371) (549755813888) := rfl
  have hBridge10 : q11EdgeS000G006082E0LogPositive.hi = N3.frac (1930999050951) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G006082E0LogValue.lo = N3.frac (965499525371) (549755813888) := rfl
  have hBridge12 : q11EdgeS000G006082E0LogValue.hi = N3.frac (1930999050951) (1099511627776) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (965499525371 : Int) * 549755813888 = (965499525371 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS000G006082E0LogPositive.lo = q11EdgeS000G006082E0LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1930999050951 : Int) * 1099511627776 = (1930999050951 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G006082E0LogPositive.hi = q11EdgeS000G006082E0LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G006082E0AtanMagnitude : Rat := ((12031981333894354559809 : Rat) / 57083734550000000000)
def q11EdgeS000G006082E0AtanReduced : Rat := ((57083734550000000000 : Rat) / 12031981333894354559809)
def q11EdgeS000G006082E0AtanRatio : Rat := ((57083734550000000000 : Rat) / 12031981333894354559809)
def q11EdgeS000G006082E0AtanDown : Rat := ((5216450071 : Rat) / 1099511627776)
def q11EdgeS000G006082E0AtanUp : Rat := ((652056259 : Rat) / 137438953472)
def q11EdgeS000G006082E0AtanIndex : Nat := 0
theorem q11EdgeS000G006082E0AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G006082E0AtanArgument = q11EdgeS000G006082E0AtanMagnitude := by
  have hBridge1 : q11EdgeS000G006082E0AtanArgument = N3.frac (12031981333894354559809) (57083734550000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (57083734550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 57083734549999999999 rfl
  have hInt5 : (0 : Int) * 57083734550000000000 ≤ (12031981333894354559809 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12031981333894354559809 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G006082E0AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G006082E0AtanMagnitude = N3.frac (12031981333894354559809) (57083734550000000000) := rfl
  have hInt8 : (57083734550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (57083734550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (12031981333894354559809 : Int) * 57083734550000000000 = (12031981333894354559809 : Int) * 57083734550000000000 := rfl
  have hBridge11 : q11EdgeS000G006082E0AtanArgument = q11EdgeS000G006082E0AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G006082E0AtanReduced_exact : q11AtanPArg082 q11EdgeS000G006082E0AtanMagnitude = q11EdgeS000G006082E0AtanReduced := by
  have hBridge1 : q11EdgeS000G006082E0AtanMagnitude = N3.frac (12031981333894354559809) (57083734550000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (57083734550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 57083734549999999999 rfl
  have hInt5 : (1 : Int) * 57083734550000000000 < (12031981333894354559809 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11974897599344354559808 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G006082E0AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (57083734550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (12031981333894354559809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (12031981333894354559809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 57083734550000000000 * (12031981333894354559809 : Int) = (57083734550000000000 : Int) * 1 * (12031981333894354559809 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G006082E0AtanMagnitude) = N3.frac (57083734550000000000) (12031981333894354559809) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G006082E0AtanReduced = N3.frac (57083734550000000000) (12031981333894354559809) := rfl
  have hInt14 : (12031981333894354559809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (12031981333894354559809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (57083734550000000000 : Int) * 12031981333894354559809 = (57083734550000000000 : Int) * 12031981333894354559809 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G006082E0AtanMagnitude) = q11EdgeS000G006082E0AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G006082E0AtanIndex_exact : atIdx q11EdgeS000G006082E0AtanReduced = q11EdgeS000G006082E0AtanIndex := by
  have hBridge1 : q11EdgeS000G006082E0AtanReduced = N3.frac (57083734550000000000) (12031981333894354559809) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (12031981333894354559809 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12031981333894354559808 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (57083734550000000000 : Int) * 8 < (1 : Int) * 12031981333894354559809 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11575311457494354559808 rfl
  have hBridge13 : q11EdgeS000G006082E0AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G006082E0AtanIndex]
theorem q11EdgeS000G006082E0AtanRatio_exact : (q11EdgeS000G006082E0AtanReduced - (q11EdgeS000G006082E0AtanIndex : Rat) / 4) / (1 + q11EdgeS000G006082E0AtanReduced * ((q11EdgeS000G006082E0AtanIndex : Rat) / 4)) = q11EdgeS000G006082E0AtanRatio := by
  have hBridge1 : q11EdgeS000G006082E0AtanReduced = N3.frac (57083734550000000000) (12031981333894354559809) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G006082E0AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G006082E0AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G006082E0AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G006082E0AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (12031981333894354559809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (12031981333894354559809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((57083734550000000000 : Int) * 1 - (0 : Int) * 12031981333894354559809) * (12031981333894354559809 : Int) = (57083734550000000000 : Int) * 12031981333894354559809 * 1 := rfl
  have hBridge16 : (q11EdgeS000G006082E0AtanReduced - ((q11EdgeS000G006082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (57083734550000000000) (12031981333894354559809) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (12031981333894354559809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (57083734550000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 12031981333894354559809 * 1 := rfl
  have hBridge22 : (q11EdgeS000G006082E0AtanReduced * ((q11EdgeS000G006082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G006082E0AtanReduced * ((q11EdgeS000G006082E0AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (12031981333894354559809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (12031981333894354559809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (57083734550000000000 : Int) * 1 * (12031981333894354559809 : Int) = (57083734550000000000 : Int) * 12031981333894354559809 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G006082E0AtanReduced - ((q11EdgeS000G006082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G006082E0AtanReduced * ((q11EdgeS000G006082E0AtanIndex : Rat) / (4 : Rat))))) = N3.frac (57083734550000000000) (12031981333894354559809) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G006082E0AtanRatio = N3.frac (57083734550000000000) (12031981333894354559809) := rfl
  have hInt35 : (12031981333894354559809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (12031981333894354559809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (57083734550000000000 : Int) * 12031981333894354559809 = (57083734550000000000 : Int) * 12031981333894354559809 := rfl
  have hBridge38 : ((q11EdgeS000G006082E0AtanReduced - ((q11EdgeS000G006082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G006082E0AtanReduced * ((q11EdgeS000G006082E0AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G006082E0AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G006082E0AtanDown_exact : rdn q11EdgeS000G006082E0AtanRatio = q11EdgeS000G006082E0AtanDown := by
  have hBridge1 : q11EdgeS000G006082E0AtanRatio = N3.frac (57083734550000000000) (12031981333894354559809) := rfl
  have hInt2 : 0 < (12031981333894354559809 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (5216450071 : Int) * 12031981333894354559809 ≤ (57083734550000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11139710310785168203561 rfl
  have hInt4 : (57083734550000000000 : Int) * 1099511627776 < ((5216450071 : Int)+1) * 12031981333894354559809 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 892271023109186356247 rfl
  have hBridge5 : (rdn q11EdgeS000G006082E0AtanRatio) = N3.frac (5216450071) 1099511627776 := root129_rdn_cert (5216450071 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G006082E0AtanDown = N3.frac (5216450071) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (5216450071 : Int) * 1099511627776 = (5216450071 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G006082E0AtanRatio) = q11EdgeS000G006082E0AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G006082E0AtanUp_exact : rup q11EdgeS000G006082E0AtanRatio = q11EdgeS000G006082E0AtanUp := by
  have hBridge1 : q11EdgeS000G006082E0AtanRatio = N3.frac (57083734550000000000) (12031981333894354559809) := rfl
  have hInt2 : 0 < (12031981333894354559809 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((5216450072 : Int)-1) * 12031981333894354559809 < (57083734550000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11139710310785168203560 rfl
  have hInt4 : (57083734550000000000 : Int) * 1099511627776 ≤ (5216450072 : Int) * 12031981333894354559809 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 892271023109186356248 rfl
  have hBridge5 : (rup q11EdgeS000G006082E0AtanRatio) = N3.frac (5216450072) 1099511627776 := root129_rup_cert (5216450072 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G006082E0AtanUp = N3.frac (652056259) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (5216450072 : Int) * 137438953472 = (652056259 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G006082E0AtanRatio) = q11EdgeS000G006082E0AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G006082E0AtanH0 : Rat := ((1278204099472076593508567999295844913804288560929273927779698387477373945221415193084639943295489618032540639661688687925699 : Rat) / (495 * 2 ^ 400))
def q11EdgeS000G006082E0AtanH1 : Rat := ((352433101252145718060974619161413407419884805836918771383112742184068828993830313789718453148963181 : Rat) / (495 * 2 ^ 320))
def q11EdgeS000G006082E0AtanH2 : Rat := ((174915047195135944358317312794731459988208972179568460030982506156083340899 : Rat) / (495 * 2 ^ 240))
def q11EdgeS000G006082E0AtanH3 : Rat := ((144686129111505861224200109020600909000447440132895 : Rat) / (693 * 2 ^ 160))
def q11EdgeS000G006082E0AtanH4 : Rat := ((13297939113598831798622567 : Rat) / (99 * 2 ^ 80))
def q11EdgeS000G006082E0AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G006082E0AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G006082E0AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G006082E0AtanP1 : Rat := ((27211351343235905041 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G006082E0AtanP2 : Rat := ((740457641925026493557527291314369211681 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G006082E0AtanP3 : Rat := ((20148853049205860471154287800155187594989765850353743983921 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G006082E0AtanP4 : Rat := ((548277519485170752419890725622849311152163114379237640489454973594933386845761 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G006082E0AtanP5 : Rat := ((14919372216308851253158841501832180285350616657102703576585203518198928289754503799223141109381201 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G006082E0AtanP6 : Rat := ((405976279198492301164813675116744573852395847863464852379511777337315911334525972521639819282129044601860300706534241 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G006082E0AtanH6_exact : hsum (-q11EdgeS000G006082E0AtanDown ^ 2) 6 0 = q11EdgeS000G006082E0AtanH6 := by
  have hBridge1 : q11EdgeS000G006082E0AtanDown = N3.frac (5216450071) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5216450071 : Int) * (5216450071 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (27211351343235905041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G006082E0AtanDown * q11EdgeS000G006082E0AtanDown) = N3.frac (27211351343235905041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G006082E0AtanDown ^ 2) = (q11EdgeS000G006082E0AtanDown * q11EdgeS000G006082E0AtanDown) := pow_two q11EdgeS000G006082E0AtanDown
  have hBridge8 : (q11EdgeS000G006082E0AtanDown ^ 2) = N3.frac (27211351343235905041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G006082E0AtanDown ^ 2)) = N3.frac (-27211351343235905041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (27211351343235905041) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G006082E0AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G006082E0AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G006082E0AtanH5_exact : hsum (-q11EdgeS000G006082E0AtanDown ^ 2) 5 1 = q11EdgeS000G006082E0AtanH5 := by
  have hBridge1 : q11EdgeS000G006082E0AtanDown = N3.frac (5216450071) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5216450071 : Int) * (5216450071 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (27211351343235905041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G006082E0AtanDown * q11EdgeS000G006082E0AtanDown) = N3.frac (27211351343235905041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G006082E0AtanDown ^ 2) = (q11EdgeS000G006082E0AtanDown * q11EdgeS000G006082E0AtanDown) := pow_two q11EdgeS000G006082E0AtanDown
  have hBridge8 : (q11EdgeS000G006082E0AtanDown ^ 2) = N3.frac (27211351343235905041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G006082E0AtanDown ^ 2)) = N3.frac (-27211351343235905041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (27211351343235905041) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G006082E0AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G006082E0AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-27211351343235905041 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G006082E0AtanDown ^ 2)) * q11EdgeS000G006082E0AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G006082E0AtanDown ^ 2)) * q11EdgeS000G006082E0AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G006082E0AtanDown ^ 2)) * q11EdgeS000G006082E0AtanH6)) = q11EdgeS000G006082E0AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G006082E0AtanDown ^ 2) 5 0 q11EdgeS000G006082E0AtanH6 q11EdgeS000G006082E0AtanH5 q11EdgeS000G006082E0AtanH6_exact hBridge33
private theorem root158SharedFracBridge_1884290daa7177e4 : q11EdgeS000G006082E0AtanH4 = N3.frac (13297939113598831798622567) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G006082E0AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G006082E0AtanH4_exact : hsum (-q11EdgeS000G006082E0AtanDown ^ 2) 4 2 = q11EdgeS000G006082E0AtanH4 := by
  have hBridge1 : q11EdgeS000G006082E0AtanDown = N3.frac (5216450071) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5216450071 : Int) * (5216450071 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (27211351343235905041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G006082E0AtanDown * q11EdgeS000G006082E0AtanDown) = N3.frac (27211351343235905041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G006082E0AtanDown ^ 2) = (q11EdgeS000G006082E0AtanDown * q11EdgeS000G006082E0AtanDown) := pow_two q11EdgeS000G006082E0AtanDown
  have hBridge8 : (q11EdgeS000G006082E0AtanDown ^ 2) = N3.frac (27211351343235905041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G006082E0AtanDown ^ 2)) = N3.frac (-27211351343235905041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (27211351343235905041) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G006082E0AtanH4 = N3.frac (13297939113598831798622567) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_1884290daa7177e4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G006082E0AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-27211351343235905041 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-27211351343235905041 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G006082E0AtanDown ^ 2)) * q11EdgeS000G006082E0AtanH5) = N3.frac (-27211351343235905041) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-27211351343235905041 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13297939113598831798622567 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G006082E0AtanDown ^ 2)) * q11EdgeS000G006082E0AtanH5)) = N3.frac (13297939113598831798622567) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13297939113598831798622567 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13297939113598831798622567 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G006082E0AtanDown ^ 2)) * q11EdgeS000G006082E0AtanH5)) = q11EdgeS000G006082E0AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G006082E0AtanDown ^ 2) 4 1 q11EdgeS000G006082E0AtanH5 q11EdgeS000G006082E0AtanH4 q11EdgeS000G006082E0AtanH5_exact hBridge33
private theorem root158SharedFracBridge_846a17a16773cb72 : q11EdgeS000G006082E0AtanH3 = N3.frac (144686129111505861224200109020600909000447440132895) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G006082E0AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G006082E0AtanH3_exact : hsum (-q11EdgeS000G006082E0AtanDown ^ 2) 3 3 = q11EdgeS000G006082E0AtanH3 := by
  have hBridge1 : q11EdgeS000G006082E0AtanDown = N3.frac (5216450071) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5216450071 : Int) * (5216450071 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (27211351343235905041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G006082E0AtanDown * q11EdgeS000G006082E0AtanDown) = N3.frac (27211351343235905041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G006082E0AtanDown ^ 2) = (q11EdgeS000G006082E0AtanDown * q11EdgeS000G006082E0AtanDown) := pow_two q11EdgeS000G006082E0AtanDown
  have hBridge8 : (q11EdgeS000G006082E0AtanDown ^ 2) = N3.frac (27211351343235905041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G006082E0AtanDown ^ 2)) = N3.frac (-27211351343235905041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (27211351343235905041) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G006082E0AtanH3 = N3.frac (144686129111505861224200109020600909000447440132895) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_846a17a16773cb72
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G006082E0AtanH4 = N3.frac (13297939113598831798622567) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_1884290daa7177e4
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-27211351343235905041 : Int) * (13297939113598831798622567 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-361854893361096852098488330158563641411660247 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G006082E0AtanDown ^ 2)) * q11EdgeS000G006082E0AtanH4) = N3.frac (-361854893361096852098488330158563641411660247) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-361854893361096852098488330158563641411660247 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144686129111505861224200109020600909000447440132895 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G006082E0AtanDown ^ 2)) * q11EdgeS000G006082E0AtanH4)) = N3.frac (144686129111505861224200109020600909000447440132895) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144686129111505861224200109020600909000447440132895 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144686129111505861224200109020600909000447440132895 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G006082E0AtanDown ^ 2)) * q11EdgeS000G006082E0AtanH4)) = q11EdgeS000G006082E0AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G006082E0AtanDown ^ 2) 3 2 q11EdgeS000G006082E0AtanH4 q11EdgeS000G006082E0AtanH3 q11EdgeS000G006082E0AtanH4_exact hBridge33
private theorem root158SharedFracBridge_6fac68ae428a99a0 : q11EdgeS000G006082E0AtanH2 = N3.frac (174915047195135944358317312794731459988208972179568460030982506156083340899) (((495 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G006082E0AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G006082E0AtanH2_exact : hsum (-q11EdgeS000G006082E0AtanDown ^ 2) 2 4 = q11EdgeS000G006082E0AtanH2 := by
  have hBridge1 : q11EdgeS000G006082E0AtanDown = N3.frac (5216450071) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5216450071 : Int) * (5216450071 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (27211351343235905041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G006082E0AtanDown * q11EdgeS000G006082E0AtanDown) = N3.frac (27211351343235905041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G006082E0AtanDown ^ 2) = (q11EdgeS000G006082E0AtanDown * q11EdgeS000G006082E0AtanDown) := pow_two q11EdgeS000G006082E0AtanDown
  have hBridge8 : (q11EdgeS000G006082E0AtanDown ^ 2) = N3.frac (27211351343235905041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G006082E0AtanDown ^ 2)) = N3.frac (-27211351343235905041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (27211351343235905041) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G006082E0AtanH2 = N3.frac (174915047195135944358317312794731459988208972179568460030982506156083340899) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_6fac68ae428a99a0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G006082E0AtanH3 = N3.frac (144686129111505861224200109020600909000447440132895) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_846a17a16773cb72
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-27211351343235905041 : Int) * (144686129111505861224200109020600909000447440132895 : Int) * (((99 * 2 ^ 240 : Nat) : Int) : Int) = (-562443584820854085827955763494615742386722223563364611301554377203385 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G006082E0AtanDown ^ 2)) * q11EdgeS000G006082E0AtanH3) = N3.frac (-562443584820854085827955763494615742386722223563364611301554377203385) (((99 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 240 : Nat) : Int) + (-562443584820854085827955763494615742386722223563364611301554377203385 : Int) * 5) * (((495 * 2 ^ 240 : Nat) : Int) : Int) = (174915047195135944358317312794731459988208972179568460030982506156083340899 : Int) * 5 * ((99 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G006082E0AtanDown ^ 2)) * q11EdgeS000G006082E0AtanH3)) = N3.frac (174915047195135944358317312794731459988208972179568460030982506156083340899) (((495 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (174915047195135944358317312794731459988208972179568460030982506156083340899 : Int) * ((495 * 2 ^ 240 : Nat) : Int) = (174915047195135944358317312794731459988208972179568460030982506156083340899 : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G006082E0AtanDown ^ 2)) * q11EdgeS000G006082E0AtanH3)) = q11EdgeS000G006082E0AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G006082E0AtanDown ^ 2) 2 3 q11EdgeS000G006082E0AtanH3 q11EdgeS000G006082E0AtanH2 q11EdgeS000G006082E0AtanH3_exact hBridge33
private theorem root158SharedFracBridge_90180471555b0c9b : q11EdgeS000G006082E0AtanH1 = N3.frac (352433101252145718060974619161413407419884805836918771383112742184068828993830313789718453148963181) (((495 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G006082E0AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G006082E0AtanH1_exact : hsum (-q11EdgeS000G006082E0AtanDown ^ 2) 1 5 = q11EdgeS000G006082E0AtanH1 := by
  have hBridge1 : q11EdgeS000G006082E0AtanDown = N3.frac (5216450071) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5216450071 : Int) * (5216450071 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (27211351343235905041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G006082E0AtanDown * q11EdgeS000G006082E0AtanDown) = N3.frac (27211351343235905041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G006082E0AtanDown ^ 2) = (q11EdgeS000G006082E0AtanDown * q11EdgeS000G006082E0AtanDown) := pow_two q11EdgeS000G006082E0AtanDown
  have hBridge8 : (q11EdgeS000G006082E0AtanDown ^ 2) = N3.frac (27211351343235905041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G006082E0AtanDown ^ 2)) = N3.frac (-27211351343235905041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (27211351343235905041) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G006082E0AtanH1 = N3.frac (352433101252145718060974619161413407419884805836918771383112742184068828993830313789718453148963181) (((495 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_90180471555b0c9b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G006082E0AtanH2 = N3.frac (174915047195135944358317312794731459988208972179568460030982506156083340899) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_6fac68ae428a99a0
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-27211351343235905041 : Int) * (174915047195135944358317312794731459988208972179568460030982506156083340899 : Int) * (((495 * 2 ^ 320 : Nat) : Int) : Int) = (-4759674804445534203962356562691489561440351928935658149123106597425759975376964070291195571859 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G006082E0AtanDown ^ 2)) * q11EdgeS000G006082E0AtanH2) = N3.frac (-4759674804445534203962356562691489561440351928935658149123106597425759975376964070291195571859) (((495 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 320 : Nat) : Int) + (-4759674804445534203962356562691489561440351928935658149123106597425759975376964070291195571859 : Int) * 3) * (((495 * 2 ^ 320 : Nat) : Int) : Int) = (352433101252145718060974619161413407419884805836918771383112742184068828993830313789718453148963181 : Int) * 3 * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G006082E0AtanDown ^ 2)) * q11EdgeS000G006082E0AtanH2)) = N3.frac (352433101252145718060974619161413407419884805836918771383112742184068828993830313789718453148963181) (((495 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (352433101252145718060974619161413407419884805836918771383112742184068828993830313789718453148963181 : Int) * ((495 * 2 ^ 320 : Nat) : Int) = (352433101252145718060974619161413407419884805836918771383112742184068828993830313789718453148963181 : Int) * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G006082E0AtanDown ^ 2)) * q11EdgeS000G006082E0AtanH2)) = q11EdgeS000G006082E0AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G006082E0AtanDown ^ 2) 1 4 q11EdgeS000G006082E0AtanH2 q11EdgeS000G006082E0AtanH1 q11EdgeS000G006082E0AtanH2_exact hBridge33
private theorem root158SharedFracBridge_c082be728ee4f073 : q11EdgeS000G006082E0AtanH0 = N3.frac (1278204099472076593508567999295844913804288560929273927779698387477373945221415193084639943295489618032540639661688687925699) (((495 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G006082E0AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G006082E0AtanH0_exact : hsum (-q11EdgeS000G006082E0AtanDown ^ 2) 0 6 = q11EdgeS000G006082E0AtanH0 := by
  have hBridge1 : q11EdgeS000G006082E0AtanDown = N3.frac (5216450071) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5216450071 : Int) * (5216450071 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (27211351343235905041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G006082E0AtanDown * q11EdgeS000G006082E0AtanDown) = N3.frac (27211351343235905041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G006082E0AtanDown ^ 2) = (q11EdgeS000G006082E0AtanDown * q11EdgeS000G006082E0AtanDown) := pow_two q11EdgeS000G006082E0AtanDown
  have hBridge8 : (q11EdgeS000G006082E0AtanDown ^ 2) = N3.frac (27211351343235905041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G006082E0AtanDown ^ 2)) = N3.frac (-27211351343235905041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (27211351343235905041) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G006082E0AtanH0 = N3.frac (1278204099472076593508567999295844913804288560929273927779698387477373945221415193084639943295489618032540639661688687925699) (((495 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c082be728ee4f073
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G006082E0AtanH1 = N3.frac (352433101252145718060974619161413407419884805836918771383112742184068828993830313789718453148963181) (((495 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_90180471555b0c9b
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-27211351343235905041 : Int) * (352433101252145718060974619161413407419884805836918771383112742184068828993830313789718453148963181 : Int) * (((495 * 2 ^ 400 : Nat) : Int) : Int) = (-9590180943158371111990845645963988915806521191711071477994010246627676921198257034506578178608528231430464821321295421 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G006082E0AtanDown ^ 2)) * q11EdgeS000G006082E0AtanH1) = N3.frac (-9590180943158371111990845645963988915806521191711071477994010246627676921198257034506578178608528231430464821321295421) (((495 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 400 : Nat) : Int) + (-9590180943158371111990845645963988915806521191711071477994010246627676921198257034506578178608528231430464821321295421 : Int) * 1) * (((495 * 2 ^ 400 : Nat) : Int) : Int) = (1278204099472076593508567999295844913804288560929273927779698387477373945221415193084639943295489618032540639661688687925699 : Int) * 1 * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G006082E0AtanDown ^ 2)) * q11EdgeS000G006082E0AtanH1)) = N3.frac (1278204099472076593508567999295844913804288560929273927779698387477373945221415193084639943295489618032540639661688687925699) (((495 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1278204099472076593508567999295844913804288560929273927779698387477373945221415193084639943295489618032540639661688687925699 : Int) * ((495 * 2 ^ 400 : Nat) : Int) = (1278204099472076593508567999295844913804288560929273927779698387477373945221415193084639943295489618032540639661688687925699 : Int) * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G006082E0AtanDown ^ 2)) * q11EdgeS000G006082E0AtanH1)) = q11EdgeS000G006082E0AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G006082E0AtanDown ^ 2) 0 5 q11EdgeS000G006082E0AtanH1 q11EdgeS000G006082E0AtanH0 q11EdgeS000G006082E0AtanH1_exact hBridge33
theorem q11EdgeS000G006082E0AtanP0_exact : (q11EdgeS000G006082E0AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G006082E0AtanP0 := by
  have hBridge1 : q11EdgeS000G006082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G006082E0AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_966178b635e48d87 : q11EdgeS000G006082E0AtanP1 = N3.frac (27211351343235905041) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G006082E0AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G006082E0AtanP1_exact : (q11EdgeS000G006082E0AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G006082E0AtanP1 := by
  have hBridge1 : q11EdgeS000G006082E0AtanP1 = N3.frac (27211351343235905041) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_966178b635e48d87
  have hBridge2 : q11EdgeS000G006082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G006082E0AtanDown = N3.frac (5216450071) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5216450071 : Int) * (5216450071 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (27211351343235905041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G006082E0AtanDown * q11EdgeS000G006082E0AtanDown) = N3.frac (27211351343235905041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G006082E0AtanDown ^ 2) = (q11EdgeS000G006082E0AtanDown * q11EdgeS000G006082E0AtanDown) := pow_two q11EdgeS000G006082E0AtanDown
  have hBridge10 : (q11EdgeS000G006082E0AtanDown ^ 2) = N3.frac (27211351343235905041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (27211351343235905041 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (27211351343235905041 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G006082E0AtanP0 * (q11EdgeS000G006082E0AtanDown ^ 2)) = N3.frac (27211351343235905041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (27211351343235905041 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (27211351343235905041 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G006082E0AtanP0 * (q11EdgeS000G006082E0AtanDown ^ 2)) = q11EdgeS000G006082E0AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G006082E0AtanDown ^ 2) 0 q11EdgeS000G006082E0AtanP0 q11EdgeS000G006082E0AtanP1 q11EdgeS000G006082E0AtanP0_exact hBridge19
private theorem root158SharedFracBridge_5eb19e2c71ccf32d : q11EdgeS000G006082E0AtanP2 = N3.frac (740457641925026493557527291314369211681) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G006082E0AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G006082E0AtanP2_exact : (q11EdgeS000G006082E0AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G006082E0AtanP2 := by
  have hBridge1 : q11EdgeS000G006082E0AtanP2 = N3.frac (740457641925026493557527291314369211681) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_5eb19e2c71ccf32d
  have hBridge2 : q11EdgeS000G006082E0AtanP1 = N3.frac (27211351343235905041) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_966178b635e48d87
  have hBridge3 : q11EdgeS000G006082E0AtanDown = N3.frac (5216450071) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5216450071 : Int) * (5216450071 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (27211351343235905041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G006082E0AtanDown * q11EdgeS000G006082E0AtanDown) = N3.frac (27211351343235905041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G006082E0AtanDown ^ 2) = (q11EdgeS000G006082E0AtanDown * q11EdgeS000G006082E0AtanDown) := pow_two q11EdgeS000G006082E0AtanDown
  have hBridge10 : (q11EdgeS000G006082E0AtanDown ^ 2) = N3.frac (27211351343235905041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (27211351343235905041 : Int) * (27211351343235905041 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (740457641925026493557527291314369211681 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G006082E0AtanP1 * (q11EdgeS000G006082E0AtanDown ^ 2)) = N3.frac (740457641925026493557527291314369211681) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (740457641925026493557527291314369211681 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (740457641925026493557527291314369211681 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G006082E0AtanP1 * (q11EdgeS000G006082E0AtanDown ^ 2)) = q11EdgeS000G006082E0AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G006082E0AtanDown ^ 2) 1 q11EdgeS000G006082E0AtanP1 q11EdgeS000G006082E0AtanP2 q11EdgeS000G006082E0AtanP1_exact hBridge19
private theorem root158SharedFracBridge_52a50a8777976c29 : q11EdgeS000G006082E0AtanP3 = N3.frac (20148853049205860471154287800155187594989765850353743983921) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G006082E0AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G006082E0AtanP3_exact : (q11EdgeS000G006082E0AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G006082E0AtanP3 := by
  have hBridge1 : q11EdgeS000G006082E0AtanP3 = N3.frac (20148853049205860471154287800155187594989765850353743983921) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_52a50a8777976c29
  have hBridge2 : q11EdgeS000G006082E0AtanP2 = N3.frac (740457641925026493557527291314369211681) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_5eb19e2c71ccf32d
  have hBridge3 : q11EdgeS000G006082E0AtanDown = N3.frac (5216450071) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5216450071 : Int) * (5216450071 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (27211351343235905041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G006082E0AtanDown * q11EdgeS000G006082E0AtanDown) = N3.frac (27211351343235905041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G006082E0AtanDown ^ 2) = (q11EdgeS000G006082E0AtanDown * q11EdgeS000G006082E0AtanDown) := pow_two q11EdgeS000G006082E0AtanDown
  have hBridge10 : (q11EdgeS000G006082E0AtanDown ^ 2) = N3.frac (27211351343235905041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (740457641925026493557527291314369211681 : Int) * (27211351343235905041 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (20148853049205860471154287800155187594989765850353743983921 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G006082E0AtanP2 * (q11EdgeS000G006082E0AtanDown ^ 2)) = N3.frac (20148853049205860471154287800155187594989765850353743983921) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (20148853049205860471154287800155187594989765850353743983921 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (20148853049205860471154287800155187594989765850353743983921 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G006082E0AtanP2 * (q11EdgeS000G006082E0AtanDown ^ 2)) = q11EdgeS000G006082E0AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G006082E0AtanDown ^ 2) 2 q11EdgeS000G006082E0AtanP2 q11EdgeS000G006082E0AtanP3 q11EdgeS000G006082E0AtanP2_exact hBridge19
private theorem root158SharedFracBridge_182196adc075638e : q11EdgeS000G006082E0AtanP4 = N3.frac (548277519485170752419890725622849311152163114379237640489454973594933386845761) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G006082E0AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G006082E0AtanP4_exact : (q11EdgeS000G006082E0AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G006082E0AtanP4 := by
  have hBridge1 : q11EdgeS000G006082E0AtanP4 = N3.frac (548277519485170752419890725622849311152163114379237640489454973594933386845761) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_182196adc075638e
  have hBridge2 : q11EdgeS000G006082E0AtanP3 = N3.frac (20148853049205860471154287800155187594989765850353743983921) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_52a50a8777976c29
  have hBridge3 : q11EdgeS000G006082E0AtanDown = N3.frac (5216450071) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5216450071 : Int) * (5216450071 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (27211351343235905041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G006082E0AtanDown * q11EdgeS000G006082E0AtanDown) = N3.frac (27211351343235905041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G006082E0AtanDown ^ 2) = (q11EdgeS000G006082E0AtanDown * q11EdgeS000G006082E0AtanDown) := pow_two q11EdgeS000G006082E0AtanDown
  have hBridge10 : (q11EdgeS000G006082E0AtanDown ^ 2) = N3.frac (27211351343235905041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (20148853049205860471154287800155187594989765850353743983921 : Int) * (27211351343235905041 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (548277519485170752419890725622849311152163114379237640489454973594933386845761 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G006082E0AtanP3 * (q11EdgeS000G006082E0AtanDown ^ 2)) = N3.frac (548277519485170752419890725622849311152163114379237640489454973594933386845761) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (548277519485170752419890725622849311152163114379237640489454973594933386845761 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (548277519485170752419890725622849311152163114379237640489454973594933386845761 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G006082E0AtanP3 * (q11EdgeS000G006082E0AtanDown ^ 2)) = q11EdgeS000G006082E0AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G006082E0AtanDown ^ 2) 3 q11EdgeS000G006082E0AtanP3 q11EdgeS000G006082E0AtanP4 q11EdgeS000G006082E0AtanP3_exact hBridge19
private theorem root158SharedFracBridge_ab9e15f29fac04d1 : q11EdgeS000G006082E0AtanP5 = N3.frac (14919372216308851253158841501832180285350616657102703576585203518198928289754503799223141109381201) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G006082E0AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G006082E0AtanP5_exact : (q11EdgeS000G006082E0AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G006082E0AtanP5 := by
  have hBridge1 : q11EdgeS000G006082E0AtanP5 = N3.frac (14919372216308851253158841501832180285350616657102703576585203518198928289754503799223141109381201) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_ab9e15f29fac04d1
  have hBridge2 : q11EdgeS000G006082E0AtanP4 = N3.frac (548277519485170752419890725622849311152163114379237640489454973594933386845761) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_182196adc075638e
  have hBridge3 : q11EdgeS000G006082E0AtanDown = N3.frac (5216450071) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5216450071 : Int) * (5216450071 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (27211351343235905041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G006082E0AtanDown * q11EdgeS000G006082E0AtanDown) = N3.frac (27211351343235905041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G006082E0AtanDown ^ 2) = (q11EdgeS000G006082E0AtanDown * q11EdgeS000G006082E0AtanDown) := pow_two q11EdgeS000G006082E0AtanDown
  have hBridge10 : (q11EdgeS000G006082E0AtanDown ^ 2) = N3.frac (27211351343235905041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (548277519485170752419890725622849311152163114379237640489454973594933386845761 : Int) * (27211351343235905041 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (14919372216308851253158841501832180285350616657102703576585203518198928289754503799223141109381201 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G006082E0AtanP4 * (q11EdgeS000G006082E0AtanDown ^ 2)) = N3.frac (14919372216308851253158841501832180285350616657102703576585203518198928289754503799223141109381201) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (14919372216308851253158841501832180285350616657102703576585203518198928289754503799223141109381201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (14919372216308851253158841501832180285350616657102703576585203518198928289754503799223141109381201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G006082E0AtanP4 * (q11EdgeS000G006082E0AtanDown ^ 2)) = q11EdgeS000G006082E0AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G006082E0AtanDown ^ 2) 4 q11EdgeS000G006082E0AtanP4 q11EdgeS000G006082E0AtanP5 q11EdgeS000G006082E0AtanP4_exact hBridge19
private theorem root158SharedFracBridge_67928587ea446112 : q11EdgeS000G006082E0AtanP6 = N3.frac (405976279198492301164813675116744573852395847863464852379511777337315911334525972521639819282129044601860300706534241) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G006082E0AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G006082E0AtanP6_exact : (q11EdgeS000G006082E0AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G006082E0AtanP6 := by
  have hBridge1 : q11EdgeS000G006082E0AtanP6 = N3.frac (405976279198492301164813675116744573852395847863464852379511777337315911334525972521639819282129044601860300706534241) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_67928587ea446112
  have hBridge2 : q11EdgeS000G006082E0AtanP5 = N3.frac (14919372216308851253158841501832180285350616657102703576585203518198928289754503799223141109381201) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_ab9e15f29fac04d1
  have hBridge3 : q11EdgeS000G006082E0AtanDown = N3.frac (5216450071) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5216450071 : Int) * (5216450071 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (27211351343235905041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G006082E0AtanDown * q11EdgeS000G006082E0AtanDown) = N3.frac (27211351343235905041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G006082E0AtanDown ^ 2) = (q11EdgeS000G006082E0AtanDown * q11EdgeS000G006082E0AtanDown) := pow_two q11EdgeS000G006082E0AtanDown
  have hBridge10 : (q11EdgeS000G006082E0AtanDown ^ 2) = N3.frac (27211351343235905041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (14919372216308851253158841501832180285350616657102703576585203518198928289754503799223141109381201 : Int) * (27211351343235905041 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (405976279198492301164813675116744573852395847863464852379511777337315911334525972521639819282129044601860300706534241 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G006082E0AtanP5 * (q11EdgeS000G006082E0AtanDown ^ 2)) = N3.frac (405976279198492301164813675116744573852395847863464852379511777337315911334525972521639819282129044601860300706534241) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (405976279198492301164813675116744573852395847863464852379511777337315911334525972521639819282129044601860300706534241 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (405976279198492301164813675116744573852395847863464852379511777337315911334525972521639819282129044601860300706534241 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G006082E0AtanP5 * (q11EdgeS000G006082E0AtanDown ^ 2)) = q11EdgeS000G006082E0AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G006082E0AtanDown ^ 2) 5 q11EdgeS000G006082E0AtanP5 q11EdgeS000G006082E0AtanP6 q11EdgeS000G006082E0AtanP5_exact hBridge19
def q11EdgeS000G006082E0AtanSeries : QI := ⟨((104789620229657057154480943980259102212440906499798891010825891994228440479854975602780758028596446359982316356699273980450414892757619642211105711993530663207 : Rat) / (6435 * 2 ^ 520)), ((104789620249745509075764353991296257826704729754920224280356849383912698628510644405312047436608828132060000728083493845704048842596918334736480900651605245657 : Rat) / (6435 * 2 ^ 520))⟩
def q11EdgeS000G006082E0AtanShifted : QI := ⟨((104789620229657057154480943980259102212440906499798891010825891994228440479854975602780758028596446359982316356699273980450414892757619642211105711993530663207 : Rat) / (6435 * 2 ^ 520)), ((104789620249745509075764353991296257826704729754920224280356849383912698628510644405312047436608828132060000728083493845704048842596918334736480900651605245657 : Rat) / (6435 * 2 ^ 520))⟩
def q11EdgeS000G006082E0AtanPositive : QI := ⟨((659754810281136980669574751285517029677651095566696157874175192871211660004382004574421559933518842963628813579773667488978458830699544602510825788655744825042695813670968651 : Rat) / (122737884521484375 * 2 ^ 520)), ((659754810281520137484754973651247092913964632255698066112631022449243956832123419592544780670421502828256639556918392716686338628813362713857978025033527953586259364241138357 : Rat) / (122737884521484375 * 2 ^ 520))⟩
def q11EdgeS000G006082E0AtanValue : QI := ⟨((430473103811 : Rat) / 274877906944), ((860946207623 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_67aa2dc91abe09bf : q11EdgeS000G006082E0AtanSeries.lo = N3.frac (104789620229657057154480943980259102212440906499798891010825891994228440479854975602780758028596446359982316356699273980450414892757619642211105711993530663207) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G006082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d732031332243446 : q11EdgeS000G006082E0AtanSeries.hi = N3.frac (104789620249745509075764353991296257826704729754920224280356849383912698628510644405312047436608828132060000728083493845704048842596918334736480900651605245657) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G006082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G006082E0AtanSeries_exact : atser q11EdgeS000G006082E0AtanRatio = q11EdgeS000G006082E0AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G006082E0AtanRatio q11EdgeS000G006082E0AtanDown q11EdgeS000G006082E0AtanUp q11EdgeS000G006082E0AtanH0 q11EdgeS000G006082E0AtanP6 q11EdgeS000G006082E0AtanSeries
    q11EdgeS000G006082E0AtanDown_exact q11EdgeS000G006082E0AtanUp_exact q11EdgeS000G006082E0AtanH0_exact q11EdgeS000G006082E0AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G006082E0AtanDown = N3.frac (5216450071) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G006082E0AtanUp = N3.frac (652056259) (137438953472) := rfl
  have hBridge6 : q11EdgeS000G006082E0AtanH0 = N3.frac (1278204099472076593508567999295844913804288560929273927779698387477373945221415193084639943295489618032540639661688687925699) (((495 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c082be728ee4f073
  have hBridge7 : q11EdgeS000G006082E0AtanP6 = N3.frac (405976279198492301164813675116744573852395847863464852379511777337315911334525972521639819282129044601860300706534241) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_67928587ea446112
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (5216450071 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5216450071 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G006082E0AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt14 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt15 : (5216450071 : Int) * (1278204099472076593508567999295844913804288560929273927779698387477373945221415193084639943295489618032540639661688687925699 : Int) * (((495 * 2 ^ 440 : Nat) : Int) : Int) = (6667687865443605008725207679035138150619369943763998806544856525714932827443801394686848741213192791965609500073601372109909391274629 : Int) * 1099511627776 * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G006082E0AtanDown * q11EdgeS000G006082E0AtanH0) = N3.frac (6667687865443605008725207679035138150619369943763998806544856525714932827443801394686848741213192791965609500073601372109909391274629) (((495 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (5216450071 : Int) * (405976279198492301164813675116744573852395847863464852379511777337315911334525972521639819282129044601860300706534241 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (2117754990449290987504145678264513165561195064107476427501108729836577776630417714111852084330689223744536332352681891628381111 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G006082E0AtanDown * q11EdgeS000G006082E0AtanP6) = N3.frac (2117754990449290987504145678264513165561195064107476427501108729836577776630417714111852084330689223744536332352681891628381111) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (2117754990449290987504145678264513165561195064107476427501108729836577776630417714111852084330689223744536332352681891628381111 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (2117754990449290987504145678264513165561195064107476427501108729836577776630417714111852084330689223744536332352681891628381111 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G006082E0AtanDown * q11EdgeS000G006082E0AtanP6) / (13 : Rat)) = N3.frac (2117754990449290987504145678264513165561195064107476427501108729836577776630417714111852084330689223744536332352681891628381111) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : ((6667687865443605008725207679035138150619369943763998806544856525714932827443801394686848741213192791965609500073601372109909391274629 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (2117754990449290987504145678264513165561195064107476427501108729836577776630417714111852084330689223744536332352681891628381111 : Int) * ((495 * 2 ^ 440 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (104789620229657057154480943980259102212440906499798891010825891994228440479854975602780758028596446359982316356699273980450414892757619642211105711993530663207 : Int) * ((495 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G006082E0AtanDown * q11EdgeS000G006082E0AtanH0) - ((q11EdgeS000G006082E0AtanDown * q11EdgeS000G006082E0AtanP6) / (13 : Rat))) = N3.frac (104789620229657057154480943980259102212440906499798891010825891994228440479854975602780758028596446359982316356699273980450414892757619642211105711993530663207) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt37 : ((6667687865443605008725207679035138150619369943763998806544856525714932827443801394686848741213192791965609500073601372109909391274629 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (2117754990449290987504145678264513165561195064107476427501108729836577776630417714111852084330689223744536332352681891628381111 : Int) * ((495 * 2 ^ 440 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (104789620229657057154480943982355679652985704577427995232307760028134023593321377266006855671134658358846429893670007543937797224264710611240260784705627963097 : Int) * ((495 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G006082E0AtanDown * q11EdgeS000G006082E0AtanH0) + ((q11EdgeS000G006082E0AtanDown * q11EdgeS000G006082E0AtanP6) / (13 : Rat))) = N3.frac (104789620229657057154480943982355679652985704577427995232307760028134023593321377266006855671134658358846429893670007543937797224264710611240260784705627963097) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((652056259 : Int) * 1099511627776 - (5216450071 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS000G006082E0AtanUp - q11EdgeS000G006082E0AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt47 : ((104789620229657057154480943982355679652985704577427995232307760028134023593321377266006855671134658358846429893670007543937797224264710611240260784705627963097 : Int) * 1099511627776 + (1 : Int) * ((6435 * 2 ^ 520 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (104789620249745509075764353991296257826704729754920224280356849383912698628510644405312047436608828132060000728083493845704048842596918334736480900651605245657 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G006082E0AtanDown * q11EdgeS000G006082E0AtanH0) + ((q11EdgeS000G006082E0AtanDown * q11EdgeS000G006082E0AtanP6) / (13 : Rat))) + (q11EdgeS000G006082E0AtanUp - q11EdgeS000G006082E0AtanDown)) = N3.frac (104789620249745509075764353991296257826704729754920224280356849383912698628510644405312047436608828132060000728083493845704048842596918334736480900651605245657) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G006082E0AtanSeries.lo = N3.frac (104789620229657057154480943980259102212440906499798891010825891994228440479854975602780758028596446359982316356699273980450414892757619642211105711993530663207) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_67aa2dc91abe09bf
  have hBridge52 : q11EdgeS000G006082E0AtanSeries.hi = N3.frac (104789620249745509075764353991296257826704729754920224280356849383912698628510644405312047436608828132060000728083493845704048842596918334736480900651605245657) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d732031332243446
  have hInt53 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt54 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt55 : (104789620229657057154480943980259102212440906499798891010825891994228440479854975602780758028596446359982316356699273980450414892757619642211105711993530663207 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (104789620229657057154480943980259102212440906499798891010825891994228440479854975602780758028596446359982316356699273980450414892757619642211105711993530663207 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G006082E0AtanDown * q11EdgeS000G006082E0AtanH0) - ((q11EdgeS000G006082E0AtanDown * q11EdgeS000G006082E0AtanP6) / (13 : Rat))) = q11EdgeS000G006082E0AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt58 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt59 : (104789620249745509075764353991296257826704729754920224280356849383912698628510644405312047436608828132060000728083493845704048842596918334736480900651605245657 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (104789620249745509075764353991296257826704729754920224280356849383912698628510644405312047436608828132060000728083493845704048842596918334736480900651605245657 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G006082E0AtanDown * q11EdgeS000G006082E0AtanH0) + ((q11EdgeS000G006082E0AtanDown * q11EdgeS000G006082E0AtanP6) / (13 : Rat))) + (q11EdgeS000G006082E0AtanUp - q11EdgeS000G006082E0AtanDown)) = q11EdgeS000G006082E0AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_d7be534c2822d073 : q11EdgeS000G006082E0AtanShifted.lo = N3.frac (104789620229657057154480943980259102212440906499798891010825891994228440479854975602780758028596446359982316356699273980450414892757619642211105711993530663207) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G006082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ea6ce9d956446c36 : q11EdgeS000G006082E0AtanShifted.hi = N3.frac (104789620249745509075764353991296257826704729754920224280356849383912698628510644405312047436608828132060000728083493845704048842596918334736480900651605245657) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G006082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G006082E0AtanShifted_exact : atanS q11EdgeS000G006082E0AtanReduced = q11EdgeS000G006082E0AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G006082E0AtanReduced q11EdgeS000G006082E0AtanRatio q11EdgeS000G006082E0AtanIndex q11EdgeS000G006082E0AtanSeries q11EdgeS000G006082E0AtanShifted
    q11EdgeS000G006082E0AtanIndex_exact q11EdgeS000G006082E0AtanRatio_exact q11EdgeS000G006082E0AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G006082E0AtanSeries.lo = N3.frac (104789620229657057154480943980259102212440906499798891010825891994228440479854975602780758028596446359982316356699273980450414892757619642211105711993530663207) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_67aa2dc91abe09bf
  have hBridge5 : q11EdgeS000G006082E0AtanSeries.hi = N3.frac (104789620249745509075764353991296257826704729754920224280356849383912698628510644405312047436608828132060000728083493845704048842596918334736480900651605245657) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d732031332243446
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt8 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt9 : ((0 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) + (104789620229657057154480943980259102212440906499798891010825891994228440479854975602780758028596446359982316356699273980450414892757619642211105711993530663207 : Int) * 1) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (104789620229657057154480943980259102212440906499798891010825891994228440479854975602780758028596446359982316356699273980450414892757619642211105711993530663207 : Int) * 1 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G006082E0AtanSeries.lo) = N3.frac (104789620229657057154480943980259102212440906499798891010825891994228440479854975602780758028596446359982316356699273980450414892757619642211105711993530663207) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt13 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt14 : ((0 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) + (104789620249745509075764353991296257826704729754920224280356849383912698628510644405312047436608828132060000728083493845704048842596918334736480900651605245657 : Int) * 1) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (104789620249745509075764353991296257826704729754920224280356849383912698628510644405312047436608828132060000728083493845704048842596918334736480900651605245657 : Int) * 1 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G006082E0AtanSeries.hi) = N3.frac (104789620249745509075764353991296257826704729754920224280356849383912698628510644405312047436608828132060000728083493845704048842596918334736480900651605245657) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G006082E0AtanShifted.lo = N3.frac (104789620229657057154480943980259102212440906499798891010825891994228440479854975602780758028596446359982316356699273980450414892757619642211105711993530663207) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d7be534c2822d073
  have hBridge17 : q11EdgeS000G006082E0AtanShifted.hi = N3.frac (104789620249745509075764353991296257826704729754920224280356849383912698628510644405312047436608828132060000728083493845704048842596918334736480900651605245657) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ea6ce9d956446c36
  have hInt18 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt19 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt20 : (104789620229657057154480943980259102212440906499798891010825891994228440479854975602780758028596446359982316356699273980450414892757619642211105711993530663207 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (104789620229657057154480943980259102212440906499798891010825891994228440479854975602780758028596446359982316356699273980450414892757619642211105711993530663207 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G006082E0AtanSeries.lo) = q11EdgeS000G006082E0AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt23 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt24 : (104789620249745509075764353991296257826704729754920224280356849383912698628510644405312047436608828132060000728083493845704048842596918334736480900651605245657 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (104789620249745509075764353991296257826704729754920224280356849383912698628510644405312047436608828132060000728083493845704048842596918334736480900651605245657 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G006082E0AtanSeries.hi) = q11EdgeS000G006082E0AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G006082E0AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_1f33c3566feb5c05 : q11EdgeS000G006082E0AtanPositive.lo = N3.frac (659754810281136980669574751285517029677651095566696157874175192871211660004382004574421559933518842963628813579773667488978458830699544602510825788655744825042695813670968651) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G006082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_88cc91418daac999 : q11EdgeS000G006082E0AtanPositive.hi = N3.frac (659754810281520137484754973651247092913964632255698066112631022449243956832123419592544780670421502828256639556918392716686338628813362713857978025033527953586259364241138357) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G006082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G006082E0AtanPositive_exact : atanP q11EdgeS000G006082E0AtanMagnitude = q11EdgeS000G006082E0AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G006082E0AtanMagnitude q11EdgeS000G006082E0AtanReduced q11EdgeS000G006082E0AtanShifted q11EdgeS000G006082E0AtanPositive
    q11EdgeS000G006082E0AtanReduced_exact q11EdgeS000G006082E0AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G006082E0AtanMagnitude = N3.frac (12031981333894354559809) (57083734550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (57083734550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 57083734549999999999 rfl
  have hInt7 : (1 : Int) * 57083734550000000000 < (12031981333894354559809 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11974897599344354559808 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G006082E0AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G006082E0AtanShifted.lo = N3.frac (104789620229657057154480943980259102212440906499798891010825891994228440479854975602780758028596446359982316356699273980450414892757619642211105711993530663207) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d7be534c2822d073
  have hBridge24 : q11EdgeS000G006082E0AtanShifted.hi = N3.frac (104789620249745509075764353991296257826704729754920224280356849383912698628510644405312047436608828132060000728083493845704048842596918334736480900651605245657) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ea6ce9d956446c36
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt33 : ((157079632679489661923 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) - (104789620249745509075764353991296257826704729754920224280356849383912698628510644405312047436608828132060000728083493845704048842596918334736480900651605245657 : Int) * 100000000000000000000) * (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) = (659754810281136980669574751285517029677651095566696157874175192871211660004382004574421559933518842963628813579773667488978458830699544602510825788655744825042695813670968651 : Int) * 100000000000000000000 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G006082E0AtanShifted.hi) = N3.frac (659754810281136980669574751285517029677651095566696157874175192871211660004382004574421559933518842963628813579773667488978458830699544602510825788655744825042695813670968651) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt42 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt43 : ((314159265358979323847 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) - (104789620229657057154480943980259102212440906499798891010825891994228440479854975602780758028596446359982316356699273980450414892757619642211105711993530663207 : Int) * 200000000000000000000) * (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) = (659754810281520137484754973651247092913964632255698066112631022449243956832123419592544780670421502828256639556918392716686338628813362713857978025033527953586259364241138357 : Int) * 200000000000000000000 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G006082E0AtanShifted.lo) = N3.frac (659754810281520137484754973651247092913964632255698066112631022449243956832123419592544780670421502828256639556918392716686338628813362713857978025033527953586259364241138357) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G006082E0AtanPositive.lo = N3.frac (659754810281136980669574751285517029677651095566696157874175192871211660004382004574421559933518842963628813579773667488978458830699544602510825788655744825042695813670968651) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1f33c3566feb5c05
  have hBridge46 : q11EdgeS000G006082E0AtanPositive.hi = N3.frac (659754810281520137484754973651247092913964632255698066112631022449243956832123419592544780670421502828256639556918392716686338628813362713857978025033527953586259364241138357) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_88cc91418daac999
  have hInt47 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt48 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt49 : (659754810281136980669574751285517029677651095566696157874175192871211660004382004574421559933518842963628813579773667488978458830699544602510825788655744825042695813670968651 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) = (659754810281136980669574751285517029677651095566696157874175192871211660004382004574421559933518842963628813579773667488978458830699544602510825788655744825042695813670968651 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G006082E0AtanShifted.hi) = q11EdgeS000G006082E0AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt52 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt53 : (659754810281520137484754973651247092913964632255698066112631022449243956832123419592544780670421502828256639556918392716686338628813362713857978025033527953586259364241138357 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) = (659754810281520137484754973651247092913964632255698066112631022449243956832123419592544780670421502828256639556918392716686338628813362713857978025033527953586259364241138357 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G006082E0AtanShifted.lo) = q11EdgeS000G006082E0AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G006082E0AtanValue_exact : atanI q11EdgeS000G006082E0AtanArgument = q11EdgeS000G006082E0AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G006082E0AtanArgument q11EdgeS000G006082E0AtanMagnitude q11EdgeS000G006082E0AtanPositive q11EdgeS000G006082E0AtanValue
    q11EdgeS000G006082E0AtanMagnitude_exact q11EdgeS000G006082E0AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G006082E0AtanArgument = N3.frac (12031981333894354559809) (57083734550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (57083734550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 57083734549999999999 rfl
  have hInt7 : (0 : Int) * 57083734550000000000 ≤ (12031981333894354559809 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12031981333894354559809 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G006082E0AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G006082E0AtanPositive.lo = N3.frac (659754810281136980669574751285517029677651095566696157874175192871211660004382004574421559933518842963628813579773667488978458830699544602510825788655744825042695813670968651) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1f33c3566feb5c05
  have hBridge10 : q11EdgeS000G006082E0AtanPositive.hi = N3.frac (659754810281520137484754973651247092913964632255698066112631022449243956832123419592544780670421502828256639556918392716686338628813362713857978025033527953586259364241138357) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_88cc91418daac999
  have hInt11 : 0 < ((122737884521484375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt12 : (1721892415244 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) ≤ (659754810281136980669574751285517029677651095566696157874175192871211660004382004574421559933518842963628813579773667488978458830699544602510825788655744825042695813670968651 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 335785568102985183532624156731243425393763939401944790024648023043294905773000852725982706334968496188549723900818188976529619398018564674396093175478149988587535535676850176 rfl
  have hInt13 : (659754810281136980669574751285517029677651095566696157874175192871211660004382004574421559933518842963628813579773667488978458830699544602510825788655744825042695813670968651 : Int) * 1099511627776 < ((1721892415244 : Int)+1) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 85499803133248275138073357250468585496517891923797648381851576030677513824280762487494154547375368836769392346398792162356641519436885411567288325274541211412464464323149823 rfl
  have hBridge14 : (rdn q11EdgeS000G006082E0AtanPositive.lo) = N3.frac (1721892415244) 1099511627776 := root129_rdn_cert (1721892415244 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((122737884521484375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt16 : ((1721892415246 : Int)-1) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) < (659754810281520137484754973651247092913964632255698066112631022449243956832123419592544780670421502828256639556918392716686338628813362713857978025033527953586259364241138357 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 335785570419026005007430070328042692931467712110956291636886320139286786361954210488107625673629375717685215502944382083513764606260486230247761421968866403696921888300204031 rfl
  have hInt17 : (659754810281520137484754973651247092913964632255698066112631022449243956832123419592544780670421502828256639556918392716686338628813362713857978025033527953586259364241138357 : Int) * 1099511627776 ≤ (1721892415246 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 85499800817207453663267443653669317958814119214786146769613278934685633235327404725369235208714489307633900744272599055372496311194963855715620078783824796303078111699795968 rfl
  have hBridge18 : (rup q11EdgeS000G006082E0AtanPositive.hi) = N3.frac (1721892415246) 1099511627776 := root129_rup_cert (1721892415246 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G006082E0AtanValue.lo = N3.frac (430473103811) (274877906944) := rfl
  have hBridge20 : q11EdgeS000G006082E0AtanValue.hi = N3.frac (860946207623) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1721892415244 : Int) * 274877906944 = (430473103811 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G006082E0AtanPositive.lo) = q11EdgeS000G006082E0AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1721892415246 : Int) * 549755813888 = (860946207623 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G006082E0AtanPositive.hi) = q11EdgeS000G006082E0AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G006082E0 : EV := ⟨⟨((-151410143211 : Rat) / 549755813888), ((-302820286169 : Rat) / 1099511627776)⟩, ⟨((965499525371 : Rat) / 1099511627776), ((1930999050951 : Rat) / 2199023255552)⟩, ⟨((430473103811 : Rat) / 274877906944), ((860946207623 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS000G006082E0AtU_exact : edge q11EdgeS000G006082E0U q11EdgeS000G006082Y = q11EdgeS000G006082E0 := by
  refine q11Edge082_exact q11EdgeS000G006082E0U q11EdgeS000G006082Y q11EdgeS000G006082E0LogArgument q11EdgeS000G006082E0AtanArgument q11EdgeS000G006082E0LogValue q11EdgeS000G006082E0AtanValue q11EdgeS000G006082E0
    q11EdgeS000G006082E0LogArgument_exact q11EdgeS000G006082E0AtanArgument_exact q11EdgeS000G006082E0LogValue_exact q11EdgeS000G006082E0AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G006082E0U = N3.frac (12031981333894354559809) (5000124275004297205000) := rfl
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
  have hInt18 : (0 : Int) * 5000124275004297205000 ≤ (12031981333894354559809 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12031981333894354559809 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G006082E0U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1000024855000859441 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1000024855000859440 rfl
  have hInt22 : (0 : Int) * 1000024855000859441 ≤ (11416746910000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11416746910000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G006082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G006082E0LogValue.lo = N3.frac (965499525371) (549755813888) := rfl
  have hBridge25 : q11EdgeS000G006082E0LogValue.hi = N3.frac (1930999050951) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (965499525371 : Int) * (1099511627776 : Int) = (965499525371 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G006082E0LogValue.lo) = N3.frac (965499525371) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1930999050951 : Int) * (2199023255552 : Int) = (1930999050951 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G006082E0LogValue.hi) = N3.frac (1930999050951) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G006082E0AtanValue.lo = N3.frac (430473103811) (274877906944) := rfl
  have hBridge37 : q11EdgeS000G006082E0AtanValue.hi = N3.frac (860946207623) (549755813888) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((965499525371 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-134012102405 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G006082E0LogValue.lo) - (1 : Rat)) = N3.frac (-134012102405) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5000124275004297205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1099538956138453337852887433216000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (12031981333894354559809 : Int) * (-134012102405 : Int) * (1099538956138453337852887433216000 : Int) = (-322486222930579748144100481048129 : Int) * 5000124275004297205000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS000G006082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G006082E0LogValue.lo) - (1 : Rat))) = N3.frac (-322486222930579748144100481048129) (1099538956138453337852887433216000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1000024855000859441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2147537023707916675493920768 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (11416746910000000 : Int) * (430473103811 : Int) * (2147537023707916675493920768 : Int) = (38395331857596433390703125 : Int) * 1000024855000859441 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS000G006082Y * q11EdgeS000G006082E0AtanValue.lo) = N3.frac (38395331857596433390703125) (2147537023707916675493920768) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1099538956138453337852887433216000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2147537023707916675493920768 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (1099538956138453337852887433216000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-322486222930579748144100481048129 : Int) * 2147537023707916675493920768 + (38395331857596433390703125 : Int) * 1099538956138453337852887433216000) * (1099538956138453337852887433216000 : Int) = (-302827813019490374248060481048129 : Int) * 1099538956138453337852887433216000 * 2147537023707916675493920768 := rfl
  have hBridge57 : ((q11EdgeS000G006082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G006082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS000G006082Y * q11EdgeS000G006082E0AtanValue.lo)) = N3.frac (-302827813019490374248060481048129) (1099538956138453337852887433216000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1930999050951 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-268024204601 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G006082E0LogValue.hi) - (1 : Rat)) = N3.frac (-268024204601) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5000124275004297205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (10995389561384533378528874332160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (12031981333894354559809 : Int) * (-268024204601 : Int) * (10995389561384533378528874332160000 : Int) = (-3224862226791113382657084707481209 : Int) * 5000124275004297205000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G006082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G006082E0LogValue.hi) - (1 : Rat))) = N3.frac (-3224862226791113382657084707481209) (10995389561384533378528874332160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1000024855000859441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4295074047415833350987841536 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (11416746910000000 : Int) * (860946207623 : Int) * (4295074047415833350987841536 : Int) = (76790663715282060116640625 : Int) * 1000024855000859441 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS000G006082Y * q11EdgeS000G006082E0AtanValue.hi) = N3.frac (76790663715282060116640625) (4295074047415833350987841536) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (10995389561384533378528874332160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4295074047415833350987841536 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (10995389561384533378528874332160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-3224862226791113382657084707481209 : Int) * 4295074047415833350987841536 + (76790663715282060116640625 : Int) * 10995389561384533378528874332160000) * (10995389561384533378528874332160000 : Int) = (-3028278127679991308758484707481209 : Int) * 10995389561384533378528874332160000 * 4295074047415833350987841536 := rfl
  have hBridge77 : ((q11EdgeS000G006082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G006082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS000G006082Y * q11EdgeS000G006082E0AtanValue.hi)) = N3.frac (-3028278127679991308758484707481209) (10995389561384533378528874332160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1099538956138453337852887433216000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-302820286422 : Int) * 1099538956138453337852887433216000 ≤ (-302827813019490374248060481048129 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1087307853244895498067601203920896 rfl
  have hInt80 : (-302827813019490374248060481048129 : Int) * 1099511627776 < ((-302820286422 : Int)+1) * 1099538956138453337852887433216000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12231102893557839785286229295103 rfl
  have hBridge81 : (rdn ((q11EdgeS000G006082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G006082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS000G006082Y * q11EdgeS000G006082E0AtanValue.lo))) = N3.frac (-302820286422) 1099511627776 := root129_rdn_cert (-302820286422 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (10995389561384533378528874332160000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-302820286169 : Int)-1) * 10995389561384533378528874332160000 < (-3028278127679991308758484707481209 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5210372779456532498791521704738815 rfl
  have hInt84 : (-3028278127679991308758484707481209 : Int) * 1099511627776 ≤ (-302820286169 : Int) * 10995389561384533378528874332160000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5785016781928000879737352627421184 rfl
  have hBridge85 : (rup ((q11EdgeS000G006082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G006082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS000G006082Y * q11EdgeS000G006082E0AtanValue.hi))) = N3.frac (-302820286169) 1099511627776 := root129_rup_cert (-302820286169 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G006082E0.g.lo = N3.frac (-151410143211) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-302820286422 : Int) * 549755813888 = (-151410143211 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G006082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G006082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS000G006082Y * q11EdgeS000G006082E0AtanValue.lo))) = q11EdgeS000G006082E0.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G006082E0.g.hi = N3.frac (-302820286169) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-302820286169 : Int) * 1099511627776 = (-302820286169 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G006082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G006082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS000G006082Y * q11EdgeS000G006082E0AtanValue.hi))) = q11EdgeS000G006082E0.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G006082E0.l.lo = N3.frac (965499525371) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (965499525371 : Int) * 1099511627776 = (965499525371 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G006082E0LogValue.lo) = q11EdgeS000G006082E0.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G006082E0.l.hi = N3.frac (1930999050951) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1930999050951 : Int) * 2199023255552 = (1930999050951 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G006082E0LogValue.hi) = q11EdgeS000G006082E0.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G006082E0.a.lo = N3.frac (430473103811) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (430473103811 : Int) * 274877906944 = (430473103811 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS000G006082E0AtanValue.lo = q11EdgeS000G006082E0.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G006082E0.a.hi = N3.frac (860946207623) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (860946207623 : Int) * 549755813888 = (860946207623 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS000G006082E0AtanValue.hi = q11EdgeS000G006082E0.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G006082E0_exact : edge (q11EdgeS000G006082X) q11EdgeS000G006082Y = q11EdgeS000G006082E0 := by
  rw [q11EdgeS000G006082E0U_exact]
  exact q11EdgeS000G006082E0AtU_exact

end Li2Lean.P0.Q11Data
end
