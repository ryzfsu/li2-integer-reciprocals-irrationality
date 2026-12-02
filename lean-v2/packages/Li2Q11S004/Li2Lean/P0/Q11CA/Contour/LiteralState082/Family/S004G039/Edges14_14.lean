/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G039.Coordinates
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
def q11EdgeS004G039082E0U : Rat := ((11705518955096909662561 : Rat) / 7173642109874103445000)
def q11EdgeS004G039082E0LogArgument : Rat := ((194013156950086977188692770170207686885078721 : Rat) / 51461141120558978443111987842560868025000000)
def q11EdgeS004G039082E0AtanArgument : Rat := ((11705518955096909662561 : Rat) / 7549435935350000000000)
theorem q11EdgeS004G039082E0U_exact : q11EdgeS004G039082X = q11EdgeS004G039082E0U := by
  have hBridge1 : q11EdgeS004G039082X = N3.frac (11705518955096909662561) (7173642109874103445000) := rfl
  have hBridge2 : q11EdgeS004G039082E0U = N3.frac (11705518955096909662561) (7173642109874103445000) := rfl
  have hInt3 : (7173642109874103445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (7173642109874103445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (11705518955096909662561 : Int) * 7173642109874103445000 = (11705518955096909662561 : Int) * 7173642109874103445000 := rfl
  have hBridge6 : q11EdgeS004G039082X = q11EdgeS004G039082E0U := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  exact hBridge6
theorem q11EdgeS004G039082E0LogArgument_exact : q11EdgeS004G039082E0U ^ 2 + q11EdgeS004G039082Y ^ 2 = q11EdgeS004G039082E0LogArgument := by
  have hBridge1 : q11EdgeS004G039082E0U = N3.frac (11705518955096909662561) (7173642109874103445000) := rfl
  have hInt2 : (7173642109874103445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (7173642109874103445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (51461141120558978443111987842560868025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (11705518955096909662561 : Int) * (11705518955096909662561 : Int) * (51461141120558978443111987842560868025000000 : Int) = (137019174008133047809070270170207686885078721 : Int) * 7173642109874103445000 * 7173642109874103445000 := rfl
  have hBridge6 : (q11EdgeS004G039082E0U * q11EdgeS004G039082E0U) = N3.frac (137019174008133047809070270170207686885078721) (51461141120558978443111987842560868025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G039082E0U ^ 2) = (q11EdgeS004G039082E0U * q11EdgeS004G039082E0U) := pow_two q11EdgeS004G039082E0U
  have hBridge8 : (q11EdgeS004G039082E0U ^ 2) = N3.frac (137019174008133047809070270170207686885078721) (51461141120558978443111987842560868025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G039082Y = N3.frac (1509887187070000000) (1434728421974820689) := rfl
  have hInt10 : (1434728421974820689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1434728421974820689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2058445644822359137724479513702434721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1509887187070000000 : Int) * (1509887187070000000 : Int) * (2058445644822359137724479513702434721 : Int) = (2279759317678157175184900000000000000 : Int) * 1434728421974820689 * 1434728421974820689 := rfl
  have hBridge14 : (q11EdgeS004G039082Y * q11EdgeS004G039082Y) = N3.frac (2279759317678157175184900000000000000) (2058445644822359137724479513702434721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G039082Y ^ 2) = (q11EdgeS004G039082Y * q11EdgeS004G039082Y) := pow_two q11EdgeS004G039082Y
  have hBridge16 : (q11EdgeS004G039082Y ^ 2) = N3.frac (2279759317678157175184900000000000000) (2058445644822359137724479513702434721) := hBridge15.trans hBridge14
  have hInt17 : (51461141120558978443111987842560868025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2058445644822359137724479513702434721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (51461141120558978443111987842560868025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((137019174008133047809070270170207686885078721 : Int) * 2058445644822359137724479513702434721 + (2279759317678157175184900000000000000 : Int) * 51461141120558978443111987842560868025000000) * (51461141120558978443111987842560868025000000 : Int) = (194013156950086977188692770170207686885078721 : Int) * 51461141120558978443111987842560868025000000 * 2058445644822359137724479513702434721 := rfl
  have hBridge21 : ((q11EdgeS004G039082E0U ^ 2) + (q11EdgeS004G039082Y ^ 2)) = N3.frac (194013156950086977188692770170207686885078721) (51461141120558978443111987842560868025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G039082E0LogArgument = N3.frac (194013156950086977188692770170207686885078721) (51461141120558978443111987842560868025000000) := rfl
  have hInt23 : (51461141120558978443111987842560868025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (51461141120558978443111987842560868025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (194013156950086977188692770170207686885078721 : Int) * 51461141120558978443111987842560868025000000 = (194013156950086977188692770170207686885078721 : Int) * 51461141120558978443111987842560868025000000 := rfl
  have hBridge26 : ((q11EdgeS004G039082E0U ^ 2) + (q11EdgeS004G039082Y ^ 2)) = q11EdgeS004G039082E0LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G039082E0AtanArgument_exact : q11EdgeS004G039082E0U / q11EdgeS004G039082Y = q11EdgeS004G039082E0AtanArgument := by
  have hBridge1 : q11EdgeS004G039082E0U = N3.frac (11705518955096909662561) (7173642109874103445000) := rfl
  have hBridge2 : q11EdgeS004G039082Y = N3.frac (1509887187070000000) (1434728421974820689) := rfl
  have hInt3 : (7173642109874103445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1434728421974820689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (7549435935350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1509887187070000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (11705518955096909662561 : Int) * 1434728421974820689 * (7549435935350000000000 : Int) = (11705518955096909662561 : Int) * 7173642109874103445000 * (1509887187070000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G039082E0U / q11EdgeS004G039082Y) = N3.frac (11705518955096909662561) (7549435935350000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G039082E0AtanArgument = N3.frac (11705518955096909662561) (7549435935350000000000) := rfl
  have hInt10 : (7549435935350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (7549435935350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (11705518955096909662561 : Int) * 7549435935350000000000 = (11705518955096909662561 : Int) * 7549435935350000000000 := rfl
  have hBridge13 : (q11EdgeS004G039082E0U / q11EdgeS004G039082Y) = q11EdgeS004G039082E0AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G039082E0LogK : Int := 2
def q11EdgeS004G039082E0LogDown : Rat := ((1036314573303 : Rat) / 1099511627776)
def q11EdgeS004G039082E0LogUp : Rat := ((129539321663 : Rat) / 137438953472)
def q11EdgeS004G039082E0LogY : Rat := ((-63197054473 : Rat) / 2135826201079)
theorem q11EdgeS004G039082E0LogK_exact : logRed q11EdgeS004G039082E0LogArgument = q11EdgeS004G039082E0LogK := by
  have hBridge1 : q11EdgeS004G039082E0LogArgument = N3.frac (194013156950086977188692770170207686885078721) (51461141120558978443111987842560868025000000) := rfl
  have hInt2 : (51461141120558978443111987842560868025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (6726172453352953995472272777109718418271681 : Int) * 194013156950086977188692770170207686885078721 + (-25358278566123321708561742336304758868628178 : Int) * 51461141120558978443111987842560868025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G039082E0LogArgument.num = (194013156950086977188692770170207686885078721 : Int) ∧ q11EdgeS004G039082E0LogArgument.den = (51461141120558978443111987842560868025000000 : Nat) := N3.canonical hInt2 (6726172453352953995472272777109718418271681) (-25358278566123321708561742336304758868628178) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 147 ≤ 194013156950086977188692770170207686885078721 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (194013156950086977188692770170207686885078721 : Nat) < 2 ^ (147 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 194013156950086977188692770170207686885078721 = 147 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 145 ≤ 51461141120558978443111987842560868025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (51461141120558978443111987842560868025000000 : Nat) < 2 ^ (145 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 51461141120558978443111987842560868025000000 = 145 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (51461141120558978443111987842560868025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (205844564482235913772447951370243472100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (194013156950086977188692770170207686885078721 : Int) * 1 * (205844564482235913772447951370243472100000000 : Int) = (194013156950086977188692770170207686885078721 : Int) * 51461141120558978443111987842560868025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS004G039082E0LogArgument / pow2z (2 : Int)) = N3.frac (194013156950086977188692770170207686885078721) (205844564482235913772447951370243472100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (205844564482235913772447951370243472100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 205844564482235913772447951370243472099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (194013156950086977188692770170207686885078721 : Int) * 3 ≤ (4 : Int) * 205844564482235913772447951370243472100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 241338787078682723523713494970350827744763837 rfl
  have hBridge42 : (q11EdgeS004G039082E0LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (205844564482235913772447951370243472100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 205844564482235913772447951370243472099999999 rfl
  have hInt45 : (2 : Int) * 205844564482235913772447951370243472100000000 ≤ (194013156950086977188692770170207686885078721 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 170350341885789104021182407770136116455236163 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G039082E0LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (147 : Int) - 145 = 2 := rfl
  have he : (Nat.log2 q11EdgeS004G039082E0LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G039082E0LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 194013156950086977188692770170207686885078721 : Int) - (Nat.log2 51461141120558978443111987842560868025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G039082E0LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS004G039082E0LogDown_exact : rdn (q11EdgeS004G039082E0LogArgument / pow2z q11EdgeS004G039082E0LogK) = q11EdgeS004G039082E0LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G039082E0LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G039082E0LogK]
  have hBridge8 : pow2z q11EdgeS004G039082E0LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G039082E0LogArgument = N3.frac (194013156950086977188692770170207686885078721) (51461141120558978443111987842560868025000000) := rfl
  have hInt10 : (51461141120558978443111987842560868025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (205844564482235913772447951370243472100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (194013156950086977188692770170207686885078721 : Int) * 1 * (205844564482235913772447951370243472100000000 : Int) = (194013156950086977188692770170207686885078721 : Int) * 51461141120558978443111987842560868025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G039082E0LogArgument / pow2z q11EdgeS004G039082E0LogK) = N3.frac (194013156950086977188692770170207686885078721) (205844564482235913772447951370243472100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (205844564482235913772447951370243472100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1036314573303 : Int) * 205844564482235913772447951370243472100000000 ≤ (194013156950086977188692770170207686885078721 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 519769042268269377352426467946226310154496 rfl
  have hInt18 : (194013156950086977188692770170207686885078721 : Int) * 1099511627776 < ((1036314573303 : Int)+1) * 205844564482235913772447951370243472100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 205324795439967644395095524902297245789845503 rfl
  have hBridge19 : (rdn (q11EdgeS004G039082E0LogArgument / pow2z q11EdgeS004G039082E0LogK)) = N3.frac (1036314573303) 1099511627776 := root129_rdn_cert (1036314573303 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G039082E0LogDown = N3.frac (1036314573303) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1036314573303 : Int) * 1099511627776 = (1036314573303 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G039082E0LogArgument / pow2z q11EdgeS004G039082E0LogK)) = q11EdgeS004G039082E0LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G039082E0LogUp_exact : rup (q11EdgeS004G039082E0LogArgument / pow2z q11EdgeS004G039082E0LogK) = q11EdgeS004G039082E0LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G039082E0LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G039082E0LogK]
  have hBridge8 : pow2z q11EdgeS004G039082E0LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G039082E0LogArgument = N3.frac (194013156950086977188692770170207686885078721) (51461141120558978443111987842560868025000000) := rfl
  have hInt10 : (51461141120558978443111987842560868025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (205844564482235913772447951370243472100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (194013156950086977188692770170207686885078721 : Int) * 1 * (205844564482235913772447951370243472100000000 : Int) = (194013156950086977188692770170207686885078721 : Int) * 51461141120558978443111987842560868025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G039082E0LogArgument / pow2z q11EdgeS004G039082E0LogK) = N3.frac (194013156950086977188692770170207686885078721) (205844564482235913772447951370243472100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (205844564482235913772447951370243472100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1036314573304 : Int)-1) * 205844564482235913772447951370243472100000000 < (194013156950086977188692770170207686885078721 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 519769042268269377352426467946226310154495 rfl
  have hInt18 : (194013156950086977188692770170207686885078721 : Int) * 1099511627776 ≤ (1036314573304 : Int) * 205844564482235913772447951370243472100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 205324795439967644395095524902297245789845504 rfl
  have hBridge19 : (rup (q11EdgeS004G039082E0LogArgument / pow2z q11EdgeS004G039082E0LogK)) = N3.frac (1036314573304) 1099511627776 := root129_rup_cert (1036314573304 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G039082E0LogUp = N3.frac (129539321663) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1036314573304 : Int) * 137438953472 = (129539321663 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G039082E0LogArgument / pow2z q11EdgeS004G039082E0LogK)) = q11EdgeS004G039082E0LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G039082E0LogY_exact : logCoordinate q11EdgeS004G039082E0LogDown = q11EdgeS004G039082E0LogY := by
  have hBridge1 : q11EdgeS004G039082E0LogDown = N3.frac (1036314573303) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1036314573303 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-63197054473 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G039082E0LogDown - (1 : Rat)) = N3.frac (-63197054473) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1036314573303 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2135826201079 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G039082E0LogDown + (1 : Rat)) = N3.frac (2135826201079) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2135826201079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2135826201079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-63197054473 : Int) * 1099511627776 * (2135826201079 : Int) = (-63197054473 : Int) * 1099511627776 * (2135826201079 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G039082E0LogDown - (1 : Rat)) / (q11EdgeS004G039082E0LogDown + (1 : Rat))) = N3.frac (-63197054473) (2135826201079) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G039082E0LogDown = ((q11EdgeS004G039082E0LogDown - (1 : Rat)) / (q11EdgeS004G039082E0LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G039082E0LogDown = N3.frac (-63197054473) (2135826201079) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G039082E0LogY = N3.frac (-63197054473) (2135826201079) := rfl
  have hInt23 : (2135826201079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2135826201079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-63197054473 : Int) * 2135826201079 = (-63197054473 : Int) * 2135826201079 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G039082E0LogDown = q11EdgeS004G039082E0LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G039082E0LogH0 : Rat := ((978117635057274864130144272412090222182398870634249041581694256909060835353756867189341282910728809375197090154954499631542644 : Rat) / 977832117303864967468157661712476965374155954440896031937132077411116655505140728785531139328601041980536462057248698353414495)
def q11EdgeS004G039082E0LogH1 : Rat := ((71489036513228400097826260411970280779488745158798159183268605880228716401311159836398495935605774981 : Rat) / 214354437209735153021286895293944067012683771861128804170475011213032419050834962783153411271721387695)
def q11EdgeS004G039082E0LogH2 : Rat := ((9403777539378571448079525863464402940071317614541080061089033900683170073504 : Rat) / 46989482078163150465363385209527134490380223136310216510076978966013006512895)
def q11EdgeS004G039082E0LogH3 : Rat := ((2061553830778286225482333993065331167798617237099855 : Rat) / 14421049718411106201315002549990684471868853004114133)
def q11EdgeS004G039082E0LogH4 : Rat := ((50215233982617652312176212 : Rat) / 451613602560339741135659859)
def q11EdgeS004G039082E0LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G039082E0LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G039082E0LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G039082E0LogP1 : Rat := ((3993867694063329307729 : Rat) / 4561753561215552940764241)
def q11EdgeS004G039082E0LogP2 : Rat := ((15950979157682735388448485815069434379137441 : Rat) / 20809595553262779511277059956696514389421144306081)
def q11EdgeS004G039082E0LogP3 : Rat := ((63706100346546573237130703443988604843736596791029421058674581489 : Rat) / 94928246622551819121946232746519463616929743709717609111266624173763649521)
def q11EdgeS004G039082E0LogP4 : Rat := ((254433736088829026551242319219405313396930106640514848666161985580805031901987168028481 : Rat) / 433039267090374046507650293523119327298351054264906675091868709521277614244111035925562447013578561)
def q11EdgeS004G039082E0LogP5 : Rat := ((1016174678845009275801883560597749315489037921848018998662425296412244281000194387452372545323498903485429649 : Rat) / 1975418418795686802965975074166620132069001928163426327145721368507306374757860058152588160259800084809164569812623633037201)
def q11EdgeS004G039082E0LogP6 : Rat := ((4058467221364261418698472035744159237489203452795104245334953450564567710908899429481131330691863006928824336764682250909301457121 : Rat) / 9011372006832020854281999453914169619988912619502209822651986866573205258656415177966426976226264797282091682055743599341795920435580102856923529441)
theorem q11EdgeS004G039082E0LogH6_exact : hsum (q11EdgeS004G039082E0LogY ^ 2) 6 0 = q11EdgeS004G039082E0LogH6 := by
  have hBridge1 : q11EdgeS004G039082E0LogY = N3.frac (-63197054473) (2135826201079) := rfl
  have hInt2 : (2135826201079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2135826201079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4561753561215552940764241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-63197054473 : Int) * (-63197054473 : Int) * (4561753561215552940764241 : Int) = (3993867694063329307729 : Int) * 2135826201079 * 2135826201079 := rfl
  have hBridge6 : (q11EdgeS004G039082E0LogY * q11EdgeS004G039082E0LogY) = N3.frac (3993867694063329307729) (4561753561215552940764241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G039082E0LogY ^ 2) = (q11EdgeS004G039082E0LogY * q11EdgeS004G039082E0LogY) := pow_two q11EdgeS004G039082E0LogY
  have hBridge8 : (q11EdgeS004G039082E0LogY ^ 2) = N3.frac (3993867694063329307729) (4561753561215552940764241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G039082E0LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G039082E0LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G039082E0LogH5_exact : hsum (q11EdgeS004G039082E0LogY ^ 2) 5 1 = q11EdgeS004G039082E0LogH5 := by
  have hBridge1 : q11EdgeS004G039082E0LogY = N3.frac (-63197054473) (2135826201079) := rfl
  have hInt2 : (2135826201079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2135826201079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4561753561215552940764241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-63197054473 : Int) * (-63197054473 : Int) * (4561753561215552940764241 : Int) = (3993867694063329307729 : Int) * 2135826201079 * 2135826201079 := rfl
  have hBridge6 : (q11EdgeS004G039082E0LogY * q11EdgeS004G039082E0LogY) = N3.frac (3993867694063329307729) (4561753561215552940764241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G039082E0LogY ^ 2) = (q11EdgeS004G039082E0LogY * q11EdgeS004G039082E0LogY) := pow_two q11EdgeS004G039082E0LogY
  have hBridge8 : (q11EdgeS004G039082E0LogY ^ 2) = N3.frac (3993867694063329307729) (4561753561215552940764241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G039082E0LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G039082E0LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4561753561215552940764241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3993867694063329307729 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4561753561215552940764241 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G039082E0LogY ^ 2) * q11EdgeS004G039082E0LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G039082E0LogY ^ 2) * q11EdgeS004G039082E0LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G039082E0LogY ^ 2) * q11EdgeS004G039082E0LogH6)) = q11EdgeS004G039082E0LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G039082E0LogY ^ 2) 5 0 q11EdgeS004G039082E0LogH6 q11EdgeS004G039082E0LogH5 q11EdgeS004G039082E0LogH6_exact hBridge32
theorem q11EdgeS004G039082E0LogH4_exact : hsum (q11EdgeS004G039082E0LogY ^ 2) 4 2 = q11EdgeS004G039082E0LogH4 := by
  have hBridge1 : q11EdgeS004G039082E0LogY = N3.frac (-63197054473) (2135826201079) := rfl
  have hInt2 : (2135826201079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2135826201079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4561753561215552940764241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-63197054473 : Int) * (-63197054473 : Int) * (4561753561215552940764241 : Int) = (3993867694063329307729 : Int) * 2135826201079 * 2135826201079 := rfl
  have hBridge6 : (q11EdgeS004G039082E0LogY * q11EdgeS004G039082E0LogY) = N3.frac (3993867694063329307729) (4561753561215552940764241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G039082E0LogY ^ 2) = (q11EdgeS004G039082E0LogY * q11EdgeS004G039082E0LogY) := pow_two q11EdgeS004G039082E0LogY
  have hBridge8 : (q11EdgeS004G039082E0LogY ^ 2) = N3.frac (3993867694063329307729) (4561753561215552940764241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G039082E0LogH4 = N3.frac (50215233982617652312176212) (451613602560339741135659859) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G039082E0LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4561753561215552940764241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (50179289173371082348406651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3993867694063329307729 : Int) * (1 : Int) * (50179289173371082348406651 : Int) = (3993867694063329307729 : Int) * 4561753561215552940764241 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G039082E0LogY ^ 2) * q11EdgeS004G039082E0LogH5) = N3.frac (3993867694063329307729) (50179289173371082348406651) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (50179289173371082348406651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (451613602560339741135659859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 50179289173371082348406651 + (3993867694063329307729 : Int) * 9) * (451613602560339741135659859 : Int) = (50215233982617652312176212 : Int) * 9 * 50179289173371082348406651 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G039082E0LogY ^ 2) * q11EdgeS004G039082E0LogH5)) = N3.frac (50215233982617652312176212) (451613602560339741135659859) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (451613602560339741135659859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (451613602560339741135659859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (50215233982617652312176212 : Int) * 451613602560339741135659859 = (50215233982617652312176212 : Int) * 451613602560339741135659859 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G039082E0LogY ^ 2) * q11EdgeS004G039082E0LogH5)) = q11EdgeS004G039082E0LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G039082E0LogY ^ 2) 4 1 q11EdgeS004G039082E0LogH5 q11EdgeS004G039082E0LogH4 q11EdgeS004G039082E0LogH5_exact hBridge32
theorem q11EdgeS004G039082E0LogH3_exact : hsum (q11EdgeS004G039082E0LogY ^ 2) 3 3 = q11EdgeS004G039082E0LogH3 := by
  have hBridge1 : q11EdgeS004G039082E0LogY = N3.frac (-63197054473) (2135826201079) := rfl
  have hInt2 : (2135826201079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2135826201079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4561753561215552940764241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-63197054473 : Int) * (-63197054473 : Int) * (4561753561215552940764241 : Int) = (3993867694063329307729 : Int) * 2135826201079 * 2135826201079 := rfl
  have hBridge6 : (q11EdgeS004G039082E0LogY * q11EdgeS004G039082E0LogY) = N3.frac (3993867694063329307729) (4561753561215552940764241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G039082E0LogY ^ 2) = (q11EdgeS004G039082E0LogY * q11EdgeS004G039082E0LogY) := pow_two q11EdgeS004G039082E0LogY
  have hBridge8 : (q11EdgeS004G039082E0LogY ^ 2) = N3.frac (3993867694063329307729) (4561753561215552940764241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G039082E0LogH3 = N3.frac (2061553830778286225482333993065331167798617237099855) (14421049718411106201315002549990684471868853004114133) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G039082E0LogH4 = N3.frac (50215233982617652312176212) (451613602560339741135659859) := rfl
  have hInt19 : (4561753561215552940764241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (451613602560339741135659859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2060149959773015171616428935712954924552693286302019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3993867694063329307729 : Int) * (50215233982617652312176212 : Int) * (2060149959773015171616428935712954924552693286302019 : Int) = (200553000753007695129293907482320463703421542548 : Int) * 4561753561215552940764241 * 451613602560339741135659859 := rfl
  have hBridge23 : ((q11EdgeS004G039082E0LogY ^ 2) * q11EdgeS004G039082E0LogH4) = N3.frac (200553000753007695129293907482320463703421542548) (2060149959773015171616428935712954924552693286302019) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2060149959773015171616428935712954924552693286302019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (14421049718411106201315002549990684471868853004114133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2060149959773015171616428935712954924552693286302019 + (200553000753007695129293907482320463703421542548 : Int) * 7) * (14421049718411106201315002549990684471868853004114133 : Int) = (2061553830778286225482333993065331167798617237099855 : Int) * 7 * 2060149959773015171616428935712954924552693286302019 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G039082E0LogY ^ 2) * q11EdgeS004G039082E0LogH4)) = N3.frac (2061553830778286225482333993065331167798617237099855) (14421049718411106201315002549990684471868853004114133) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (14421049718411106201315002549990684471868853004114133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (14421049718411106201315002549990684471868853004114133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2061553830778286225482333993065331167798617237099855 : Int) * 14421049718411106201315002549990684471868853004114133 = (2061553830778286225482333993065331167798617237099855 : Int) * 14421049718411106201315002549990684471868853004114133 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G039082E0LogY ^ 2) * q11EdgeS004G039082E0LogH4)) = q11EdgeS004G039082E0LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G039082E0LogY ^ 2) 3 2 q11EdgeS004G039082E0LogH4 q11EdgeS004G039082E0LogH3 q11EdgeS004G039082E0LogH4_exact hBridge32
theorem q11EdgeS004G039082E0LogH2_exact : hsum (q11EdgeS004G039082E0LogY ^ 2) 2 4 = q11EdgeS004G039082E0LogH2 := by
  have hBridge1 : q11EdgeS004G039082E0LogY = N3.frac (-63197054473) (2135826201079) := rfl
  have hInt2 : (2135826201079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2135826201079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4561753561215552940764241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-63197054473 : Int) * (-63197054473 : Int) * (4561753561215552940764241 : Int) = (3993867694063329307729 : Int) * 2135826201079 * 2135826201079 := rfl
  have hBridge6 : (q11EdgeS004G039082E0LogY * q11EdgeS004G039082E0LogY) = N3.frac (3993867694063329307729) (4561753561215552940764241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G039082E0LogY ^ 2) = (q11EdgeS004G039082E0LogY * q11EdgeS004G039082E0LogY) := pow_two q11EdgeS004G039082E0LogY
  have hBridge8 : (q11EdgeS004G039082E0LogY ^ 2) = N3.frac (3993867694063329307729) (4561753561215552940764241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G039082E0LogH2 = N3.frac (9403777539378571448079525863464402940071317614541080061089033900683170073504) (46989482078163150465363385209527134490380223136310216510076978966013006512895) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G039082E0LogH3 = N3.frac (2061553830778286225482333993065331167798617237099855) (14421049718411106201315002549990684471868853004114133) := rfl
  have hInt19 : (4561753561215552940764241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (14421049718411106201315002549990684471868853004114133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9397896415632630093072677041905426898076044627262043302015395793202601302579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3993867694063329307729 : Int) * (2061553830778286225482333993065331167798617237099855 : Int) * (9397896415632630093072677041905426898076044627262043302015395793202601302579 : Int) = (1176224749188271001369764311795208399054597455807351814727621496113754185 : Int) * 4561753561215552940764241 * 14421049718411106201315002549990684471868853004114133 := rfl
  have hBridge23 : ((q11EdgeS004G039082E0LogY ^ 2) * q11EdgeS004G039082E0LogH3) = N3.frac (1176224749188271001369764311795208399054597455807351814727621496113754185) (9397896415632630093072677041905426898076044627262043302015395793202601302579) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9397896415632630093072677041905426898076044627262043302015395793202601302579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (46989482078163150465363385209527134490380223136310216510076978966013006512895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9397896415632630093072677041905426898076044627262043302015395793202601302579 + (1176224749188271001369764311795208399054597455807351814727621496113754185 : Int) * 5) * (46989482078163150465363385209527134490380223136310216510076978966013006512895 : Int) = (9403777539378571448079525863464402940071317614541080061089033900683170073504 : Int) * 5 * 9397896415632630093072677041905426898076044627262043302015395793202601302579 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G039082E0LogY ^ 2) * q11EdgeS004G039082E0LogH3)) = N3.frac (9403777539378571448079525863464402940071317614541080061089033900683170073504) (46989482078163150465363385209527134490380223136310216510076978966013006512895) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (46989482078163150465363385209527134490380223136310216510076978966013006512895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (46989482078163150465363385209527134490380223136310216510076978966013006512895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (9403777539378571448079525863464402940071317614541080061089033900683170073504 : Int) * 46989482078163150465363385209527134490380223136310216510076978966013006512895 = (9403777539378571448079525863464402940071317614541080061089033900683170073504 : Int) * 46989482078163150465363385209527134490380223136310216510076978966013006512895 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G039082E0LogY ^ 2) * q11EdgeS004G039082E0LogH3)) = q11EdgeS004G039082E0LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G039082E0LogY ^ 2) 2 3 q11EdgeS004G039082E0LogH3 q11EdgeS004G039082E0LogH2 q11EdgeS004G039082E0LogH3_exact hBridge32
theorem q11EdgeS004G039082E0LogH1_exact : hsum (q11EdgeS004G039082E0LogY ^ 2) 1 5 = q11EdgeS004G039082E0LogH1 := by
  have hBridge1 : q11EdgeS004G039082E0LogY = N3.frac (-63197054473) (2135826201079) := rfl
  have hInt2 : (2135826201079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2135826201079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4561753561215552940764241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-63197054473 : Int) * (-63197054473 : Int) * (4561753561215552940764241 : Int) = (3993867694063329307729 : Int) * 2135826201079 * 2135826201079 := rfl
  have hBridge6 : (q11EdgeS004G039082E0LogY * q11EdgeS004G039082E0LogY) = N3.frac (3993867694063329307729) (4561753561215552940764241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G039082E0LogY ^ 2) = (q11EdgeS004G039082E0LogY * q11EdgeS004G039082E0LogY) := pow_two q11EdgeS004G039082E0LogY
  have hBridge8 : (q11EdgeS004G039082E0LogY ^ 2) = N3.frac (3993867694063329307729) (4561753561215552940764241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G039082E0LogH1 = N3.frac (71489036513228400097826260411970280779488745158798159183268605880228716401311159836398495935605774981) (214354437209735153021286895293944067012683771861128804170475011213032419050834962783153411271721387695) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G039082E0LogH2 = N3.frac (9403777539378571448079525863464402940071317614541080061089033900683170073504) (46989482078163150465363385209527134490380223136310216510076978966013006512895) := rfl
  have hInt19 : (4561753561215552940764241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (46989482078163150465363385209527134490380223136310216510076978966013006512895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (214354437209735153021286895293944067012683771861128804170475011213032419050834962783153411271721387695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3993867694063329307729 : Int) * (9403777539378571448079525863464402940071317614541080061089033900683170073504 : Int) * (214354437209735153021286895293944067012683771861128804170475011213032419050834962783153411271721387695 : Int) = (37557443316682424063961980655591775260821205088557793110268809217910051032838908680692178365312416 : Int) * 4561753561215552940764241 * 46989482078163150465363385209527134490380223136310216510076978966013006512895 := rfl
  have hBridge23 : ((q11EdgeS004G039082E0LogY ^ 2) * q11EdgeS004G039082E0LogH2) = N3.frac (37557443316682424063961980655591775260821205088557793110268809217910051032838908680692178365312416) (214354437209735153021286895293944067012683771861128804170475011213032419050834962783153411271721387695) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (214354437209735153021286895293944067012683771861128804170475011213032419050834962783153411271721387695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (214354437209735153021286895293944067012683771861128804170475011213032419050834962783153411271721387695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 214354437209735153021286895293944067012683771861128804170475011213032419050834962783153411271721387695 + (37557443316682424063961980655591775260821205088557793110268809217910051032838908680692178365312416 : Int) * 3) * (214354437209735153021286895293944067012683771861128804170475011213032419050834962783153411271721387695 : Int) = (71489036513228400097826260411970280779488745158798159183268605880228716401311159836398495935605774981 : Int) * 3 * 214354437209735153021286895293944067012683771861128804170475011213032419050834962783153411271721387695 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G039082E0LogY ^ 2) * q11EdgeS004G039082E0LogH2)) = N3.frac (71489036513228400097826260411970280779488745158798159183268605880228716401311159836398495935605774981) (214354437209735153021286895293944067012683771861128804170475011213032419050834962783153411271721387695) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (214354437209735153021286895293944067012683771861128804170475011213032419050834962783153411271721387695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (214354437209735153021286895293944067012683771861128804170475011213032419050834962783153411271721387695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (71489036513228400097826260411970280779488745158798159183268605880228716401311159836398495935605774981 : Int) * 214354437209735153021286895293944067012683771861128804170475011213032419050834962783153411271721387695 = (71489036513228400097826260411970280779488745158798159183268605880228716401311159836398495935605774981 : Int) * 214354437209735153021286895293944067012683771861128804170475011213032419050834962783153411271721387695 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G039082E0LogY ^ 2) * q11EdgeS004G039082E0LogH2)) = q11EdgeS004G039082E0LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G039082E0LogY ^ 2) 1 4 q11EdgeS004G039082E0LogH2 q11EdgeS004G039082E0LogH1 q11EdgeS004G039082E0LogH2_exact hBridge32
theorem q11EdgeS004G039082E0LogH0_exact : hsum (q11EdgeS004G039082E0LogY ^ 2) 0 6 = q11EdgeS004G039082E0LogH0 := by
  have hBridge1 : q11EdgeS004G039082E0LogY = N3.frac (-63197054473) (2135826201079) := rfl
  have hInt2 : (2135826201079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2135826201079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4561753561215552940764241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-63197054473 : Int) * (-63197054473 : Int) * (4561753561215552940764241 : Int) = (3993867694063329307729 : Int) * 2135826201079 * 2135826201079 := rfl
  have hBridge6 : (q11EdgeS004G039082E0LogY * q11EdgeS004G039082E0LogY) = N3.frac (3993867694063329307729) (4561753561215552940764241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G039082E0LogY ^ 2) = (q11EdgeS004G039082E0LogY * q11EdgeS004G039082E0LogY) := pow_two q11EdgeS004G039082E0LogY
  have hBridge8 : (q11EdgeS004G039082E0LogY ^ 2) = N3.frac (3993867694063329307729) (4561753561215552940764241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G039082E0LogH0 = N3.frac (978117635057274864130144272412090222182398870634249041581694256909060835353756867189341282910728809375197090154954499631542644) (977832117303864967468157661712476965374155954440896031937132077411116655505140728785531139328601041980536462057248698353414495) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G039082E0LogH1 = N3.frac (71489036513228400097826260411970280779488745158798159183268605880228716401311159836398495935605774981) (214354437209735153021286895293944067012683771861128804170475011213032419050834962783153411271721387695) := rfl
  have hInt19 : (4561753561215552940764241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (214354437209735153021286895293944067012683771861128804170475011213032419050834962783153411271721387695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (977832117303864967468157661712476965374155954440896031937132077411116655505140728785531139328601041980536462057248698353414495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3993867694063329307729 : Int) * (71489036513228400097826260411970280779488745158798159183268605880228716401311159836398495935605774981 : Int) * (977832117303864967468157661712476965374155954440896031937132077411116655505140728785531139328601041980536462057248698353414495 : Int) = (285517753409896661986610699613256808242916193353009644562179497944179848616138403810143582127767394660628097705801278128149 : Int) * 4561753561215552940764241 * 214354437209735153021286895293944067012683771861128804170475011213032419050834962783153411271721387695 := rfl
  have hBridge23 : ((q11EdgeS004G039082E0LogY ^ 2) * q11EdgeS004G039082E0LogH1) = N3.frac (285517753409896661986610699613256808242916193353009644562179497944179848616138403810143582127767394660628097705801278128149) (977832117303864967468157661712476965374155954440896031937132077411116655505140728785531139328601041980536462057248698353414495) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (977832117303864967468157661712476965374155954440896031937132077411116655505140728785531139328601041980536462057248698353414495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (977832117303864967468157661712476965374155954440896031937132077411116655505140728785531139328601041980536462057248698353414495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 977832117303864967468157661712476965374155954440896031937132077411116655505140728785531139328601041980536462057248698353414495 + (285517753409896661986610699613256808242916193353009644562179497944179848616138403810143582127767394660628097705801278128149 : Int) * 1) * (977832117303864967468157661712476965374155954440896031937132077411116655505140728785531139328601041980536462057248698353414495 : Int) = (978117635057274864130144272412090222182398870634249041581694256909060835353756867189341282910728809375197090154954499631542644 : Int) * 1 * 977832117303864967468157661712476965374155954440896031937132077411116655505140728785531139328601041980536462057248698353414495 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G039082E0LogY ^ 2) * q11EdgeS004G039082E0LogH1)) = N3.frac (978117635057274864130144272412090222182398870634249041581694256909060835353756867189341282910728809375197090154954499631542644) (977832117303864967468157661712476965374155954440896031937132077411116655505140728785531139328601041980536462057248698353414495) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (977832117303864967468157661712476965374155954440896031937132077411116655505140728785531139328601041980536462057248698353414495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (977832117303864967468157661712476965374155954440896031937132077411116655505140728785531139328601041980536462057248698353414495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (978117635057274864130144272412090222182398870634249041581694256909060835353756867189341282910728809375197090154954499631542644 : Int) * 977832117303864967468157661712476965374155954440896031937132077411116655505140728785531139328601041980536462057248698353414495 = (978117635057274864130144272412090222182398870634249041581694256909060835353756867189341282910728809375197090154954499631542644 : Int) * 977832117303864967468157661712476965374155954440896031937132077411116655505140728785531139328601041980536462057248698353414495 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G039082E0LogY ^ 2) * q11EdgeS004G039082E0LogH1)) = q11EdgeS004G039082E0LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G039082E0LogY ^ 2) 0 5 q11EdgeS004G039082E0LogH1 q11EdgeS004G039082E0LogH0 q11EdgeS004G039082E0LogH1_exact hBridge32
theorem q11EdgeS004G039082E0LogP0_exact : (q11EdgeS004G039082E0LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G039082E0LogP0 := by
  have hBridge1 : q11EdgeS004G039082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G039082E0LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G039082E0LogP1_exact : (q11EdgeS004G039082E0LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G039082E0LogP1 := by
  have hBridge1 : q11EdgeS004G039082E0LogP1 = N3.frac (3993867694063329307729) (4561753561215552940764241) := rfl
  have hBridge2 : q11EdgeS004G039082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G039082E0LogY = N3.frac (-63197054473) (2135826201079) := rfl
  have hInt4 : (2135826201079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2135826201079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4561753561215552940764241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-63197054473 : Int) * (-63197054473 : Int) * (4561753561215552940764241 : Int) = (3993867694063329307729 : Int) * 2135826201079 * 2135826201079 := rfl
  have hBridge8 : (q11EdgeS004G039082E0LogY * q11EdgeS004G039082E0LogY) = N3.frac (3993867694063329307729) (4561753561215552940764241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G039082E0LogY ^ 2) = (q11EdgeS004G039082E0LogY * q11EdgeS004G039082E0LogY) := pow_two q11EdgeS004G039082E0LogY
  have hBridge10 : (q11EdgeS004G039082E0LogY ^ 2) = N3.frac (3993867694063329307729) (4561753561215552940764241) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4561753561215552940764241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4561753561215552940764241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (3993867694063329307729 : Int) * (4561753561215552940764241 : Int) = (3993867694063329307729 : Int) * 1 * 4561753561215552940764241 := rfl
  have hBridge15 : (q11EdgeS004G039082E0LogP0 * (q11EdgeS004G039082E0LogY ^ 2)) = N3.frac (3993867694063329307729) (4561753561215552940764241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4561753561215552940764241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4561753561215552940764241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3993867694063329307729 : Int) * 4561753561215552940764241 = (3993867694063329307729 : Int) * 4561753561215552940764241 := rfl
  have hBridge19 : (q11EdgeS004G039082E0LogP0 * (q11EdgeS004G039082E0LogY ^ 2)) = q11EdgeS004G039082E0LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G039082E0LogY ^ 2) 0 q11EdgeS004G039082E0LogP0 q11EdgeS004G039082E0LogP1 q11EdgeS004G039082E0LogP0_exact hBridge19
theorem q11EdgeS004G039082E0LogP2_exact : (q11EdgeS004G039082E0LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G039082E0LogP2 := by
  have hBridge1 : q11EdgeS004G039082E0LogP2 = N3.frac (15950979157682735388448485815069434379137441) (20809595553262779511277059956696514389421144306081) := rfl
  have hBridge2 : q11EdgeS004G039082E0LogP1 = N3.frac (3993867694063329307729) (4561753561215552940764241) := rfl
  have hBridge3 : q11EdgeS004G039082E0LogY = N3.frac (-63197054473) (2135826201079) := rfl
  have hInt4 : (2135826201079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2135826201079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4561753561215552940764241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-63197054473 : Int) * (-63197054473 : Int) * (4561753561215552940764241 : Int) = (3993867694063329307729 : Int) * 2135826201079 * 2135826201079 := rfl
  have hBridge8 : (q11EdgeS004G039082E0LogY * q11EdgeS004G039082E0LogY) = N3.frac (3993867694063329307729) (4561753561215552940764241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G039082E0LogY ^ 2) = (q11EdgeS004G039082E0LogY * q11EdgeS004G039082E0LogY) := pow_two q11EdgeS004G039082E0LogY
  have hBridge10 : (q11EdgeS004G039082E0LogY ^ 2) = N3.frac (3993867694063329307729) (4561753561215552940764241) := hBridge9.trans hBridge8
  have hInt11 : (4561753561215552940764241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4561753561215552940764241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (20809595553262779511277059956696514389421144306081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3993867694063329307729 : Int) * (3993867694063329307729 : Int) * (20809595553262779511277059956696514389421144306081 : Int) = (15950979157682735388448485815069434379137441 : Int) * 4561753561215552940764241 * 4561753561215552940764241 := rfl
  have hBridge15 : (q11EdgeS004G039082E0LogP1 * (q11EdgeS004G039082E0LogY ^ 2)) = N3.frac (15950979157682735388448485815069434379137441) (20809595553262779511277059956696514389421144306081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (20809595553262779511277059956696514389421144306081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (20809595553262779511277059956696514389421144306081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (15950979157682735388448485815069434379137441 : Int) * 20809595553262779511277059956696514389421144306081 = (15950979157682735388448485815069434379137441 : Int) * 20809595553262779511277059956696514389421144306081 := rfl
  have hBridge19 : (q11EdgeS004G039082E0LogP1 * (q11EdgeS004G039082E0LogY ^ 2)) = q11EdgeS004G039082E0LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G039082E0LogY ^ 2) 1 q11EdgeS004G039082E0LogP1 q11EdgeS004G039082E0LogP2 q11EdgeS004G039082E0LogP1_exact hBridge19
theorem q11EdgeS004G039082E0LogP3_exact : (q11EdgeS004G039082E0LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G039082E0LogP3 := by
  have hBridge1 : q11EdgeS004G039082E0LogP3 = N3.frac (63706100346546573237130703443988604843736596791029421058674581489) (94928246622551819121946232746519463616929743709717609111266624173763649521) := rfl
  have hBridge2 : q11EdgeS004G039082E0LogP2 = N3.frac (15950979157682735388448485815069434379137441) (20809595553262779511277059956696514389421144306081) := rfl
  have hBridge3 : q11EdgeS004G039082E0LogY = N3.frac (-63197054473) (2135826201079) := rfl
  have hInt4 : (2135826201079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2135826201079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4561753561215552940764241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-63197054473 : Int) * (-63197054473 : Int) * (4561753561215552940764241 : Int) = (3993867694063329307729 : Int) * 2135826201079 * 2135826201079 := rfl
  have hBridge8 : (q11EdgeS004G039082E0LogY * q11EdgeS004G039082E0LogY) = N3.frac (3993867694063329307729) (4561753561215552940764241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G039082E0LogY ^ 2) = (q11EdgeS004G039082E0LogY * q11EdgeS004G039082E0LogY) := pow_two q11EdgeS004G039082E0LogY
  have hBridge10 : (q11EdgeS004G039082E0LogY ^ 2) = N3.frac (3993867694063329307729) (4561753561215552940764241) := hBridge9.trans hBridge8
  have hInt11 : (20809595553262779511277059956696514389421144306081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4561753561215552940764241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (94928246622551819121946232746519463616929743709717609111266624173763649521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (15950979157682735388448485815069434379137441 : Int) * (3993867694063329307729 : Int) * (94928246622551819121946232746519463616929743709717609111266624173763649521 : Int) = (63706100346546573237130703443988604843736596791029421058674581489 : Int) * 20809595553262779511277059956696514389421144306081 * 4561753561215552940764241 := rfl
  have hBridge15 : (q11EdgeS004G039082E0LogP2 * (q11EdgeS004G039082E0LogY ^ 2)) = N3.frac (63706100346546573237130703443988604843736596791029421058674581489) (94928246622551819121946232746519463616929743709717609111266624173763649521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (94928246622551819121946232746519463616929743709717609111266624173763649521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (94928246622551819121946232746519463616929743709717609111266624173763649521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (63706100346546573237130703443988604843736596791029421058674581489 : Int) * 94928246622551819121946232746519463616929743709717609111266624173763649521 = (63706100346546573237130703443988604843736596791029421058674581489 : Int) * 94928246622551819121946232746519463616929743709717609111266624173763649521 := rfl
  have hBridge19 : (q11EdgeS004G039082E0LogP2 * (q11EdgeS004G039082E0LogY ^ 2)) = q11EdgeS004G039082E0LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G039082E0LogY ^ 2) 2 q11EdgeS004G039082E0LogP2 q11EdgeS004G039082E0LogP3 q11EdgeS004G039082E0LogP2_exact hBridge19
theorem q11EdgeS004G039082E0LogP4_exact : (q11EdgeS004G039082E0LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G039082E0LogP4 := by
  have hBridge1 : q11EdgeS004G039082E0LogP4 = N3.frac (254433736088829026551242319219405313396930106640514848666161985580805031901987168028481) (433039267090374046507650293523119327298351054264906675091868709521277614244111035925562447013578561) := rfl
  have hBridge2 : q11EdgeS004G039082E0LogP3 = N3.frac (63706100346546573237130703443988604843736596791029421058674581489) (94928246622551819121946232746519463616929743709717609111266624173763649521) := rfl
  have hBridge3 : q11EdgeS004G039082E0LogY = N3.frac (-63197054473) (2135826201079) := rfl
  have hInt4 : (2135826201079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2135826201079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4561753561215552940764241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-63197054473 : Int) * (-63197054473 : Int) * (4561753561215552940764241 : Int) = (3993867694063329307729 : Int) * 2135826201079 * 2135826201079 := rfl
  have hBridge8 : (q11EdgeS004G039082E0LogY * q11EdgeS004G039082E0LogY) = N3.frac (3993867694063329307729) (4561753561215552940764241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G039082E0LogY ^ 2) = (q11EdgeS004G039082E0LogY * q11EdgeS004G039082E0LogY) := pow_two q11EdgeS004G039082E0LogY
  have hBridge10 : (q11EdgeS004G039082E0LogY ^ 2) = N3.frac (3993867694063329307729) (4561753561215552940764241) := hBridge9.trans hBridge8
  have hInt11 : (94928246622551819121946232746519463616929743709717609111266624173763649521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4561753561215552940764241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (433039267090374046507650293523119327298351054264906675091868709521277614244111035925562447013578561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (63706100346546573237130703443988604843736596791029421058674581489 : Int) * (3993867694063329307729 : Int) * (433039267090374046507650293523119327298351054264906675091868709521277614244111035925562447013578561 : Int) = (254433736088829026551242319219405313396930106640514848666161985580805031901987168028481 : Int) * 94928246622551819121946232746519463616929743709717609111266624173763649521 * 4561753561215552940764241 := rfl
  have hBridge15 : (q11EdgeS004G039082E0LogP3 * (q11EdgeS004G039082E0LogY ^ 2)) = N3.frac (254433736088829026551242319219405313396930106640514848666161985580805031901987168028481) (433039267090374046507650293523119327298351054264906675091868709521277614244111035925562447013578561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (433039267090374046507650293523119327298351054264906675091868709521277614244111035925562447013578561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (433039267090374046507650293523119327298351054264906675091868709521277614244111035925562447013578561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (254433736088829026551242319219405313396930106640514848666161985580805031901987168028481 : Int) * 433039267090374046507650293523119327298351054264906675091868709521277614244111035925562447013578561 = (254433736088829026551242319219405313396930106640514848666161985580805031901987168028481 : Int) * 433039267090374046507650293523119327298351054264906675091868709521277614244111035925562447013578561 := rfl
  have hBridge19 : (q11EdgeS004G039082E0LogP3 * (q11EdgeS004G039082E0LogY ^ 2)) = q11EdgeS004G039082E0LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G039082E0LogY ^ 2) 3 q11EdgeS004G039082E0LogP3 q11EdgeS004G039082E0LogP4 q11EdgeS004G039082E0LogP3_exact hBridge19
theorem q11EdgeS004G039082E0LogP5_exact : (q11EdgeS004G039082E0LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G039082E0LogP5 := by
  have hBridge1 : q11EdgeS004G039082E0LogP5 = N3.frac (1016174678845009275801883560597749315489037921848018998662425296412244281000194387452372545323498903485429649) (1975418418795686802965975074166620132069001928163426327145721368507306374757860058152588160259800084809164569812623633037201) := rfl
  have hBridge2 : q11EdgeS004G039082E0LogP4 = N3.frac (254433736088829026551242319219405313396930106640514848666161985580805031901987168028481) (433039267090374046507650293523119327298351054264906675091868709521277614244111035925562447013578561) := rfl
  have hBridge3 : q11EdgeS004G039082E0LogY = N3.frac (-63197054473) (2135826201079) := rfl
  have hInt4 : (2135826201079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2135826201079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4561753561215552940764241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-63197054473 : Int) * (-63197054473 : Int) * (4561753561215552940764241 : Int) = (3993867694063329307729 : Int) * 2135826201079 * 2135826201079 := rfl
  have hBridge8 : (q11EdgeS004G039082E0LogY * q11EdgeS004G039082E0LogY) = N3.frac (3993867694063329307729) (4561753561215552940764241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G039082E0LogY ^ 2) = (q11EdgeS004G039082E0LogY * q11EdgeS004G039082E0LogY) := pow_two q11EdgeS004G039082E0LogY
  have hBridge10 : (q11EdgeS004G039082E0LogY ^ 2) = N3.frac (3993867694063329307729) (4561753561215552940764241) := hBridge9.trans hBridge8
  have hInt11 : (433039267090374046507650293523119327298351054264906675091868709521277614244111035925562447013578561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4561753561215552940764241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1975418418795686802965975074166620132069001928163426327145721368507306374757860058152588160259800084809164569812623633037201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (254433736088829026551242319219405313396930106640514848666161985580805031901987168028481 : Int) * (3993867694063329307729 : Int) * (1975418418795686802965975074166620132069001928163426327145721368507306374757860058152588160259800084809164569812623633037201 : Int) = (1016174678845009275801883560597749315489037921848018998662425296412244281000194387452372545323498903485429649 : Int) * 433039267090374046507650293523119327298351054264906675091868709521277614244111035925562447013578561 * 4561753561215552940764241 := rfl
  have hBridge15 : (q11EdgeS004G039082E0LogP4 * (q11EdgeS004G039082E0LogY ^ 2)) = N3.frac (1016174678845009275801883560597749315489037921848018998662425296412244281000194387452372545323498903485429649) (1975418418795686802965975074166620132069001928163426327145721368507306374757860058152588160259800084809164569812623633037201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1975418418795686802965975074166620132069001928163426327145721368507306374757860058152588160259800084809164569812623633037201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1975418418795686802965975074166620132069001928163426327145721368507306374757860058152588160259800084809164569812623633037201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1016174678845009275801883560597749315489037921848018998662425296412244281000194387452372545323498903485429649 : Int) * 1975418418795686802965975074166620132069001928163426327145721368507306374757860058152588160259800084809164569812623633037201 = (1016174678845009275801883560597749315489037921848018998662425296412244281000194387452372545323498903485429649 : Int) * 1975418418795686802965975074166620132069001928163426327145721368507306374757860058152588160259800084809164569812623633037201 := rfl
  have hBridge19 : (q11EdgeS004G039082E0LogP4 * (q11EdgeS004G039082E0LogY ^ 2)) = q11EdgeS004G039082E0LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G039082E0LogY ^ 2) 4 q11EdgeS004G039082E0LogP4 q11EdgeS004G039082E0LogP5 q11EdgeS004G039082E0LogP4_exact hBridge19
theorem q11EdgeS004G039082E0LogP6_exact : (q11EdgeS004G039082E0LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G039082E0LogP6 := by
  have hBridge1 : q11EdgeS004G039082E0LogP6 = N3.frac (4058467221364261418698472035744159237489203452795104245334953450564567710908899429481131330691863006928824336764682250909301457121) (9011372006832020854281999453914169619988912619502209822651986866573205258656415177966426976226264797282091682055743599341795920435580102856923529441) := rfl
  have hBridge2 : q11EdgeS004G039082E0LogP5 = N3.frac (1016174678845009275801883560597749315489037921848018998662425296412244281000194387452372545323498903485429649) (1975418418795686802965975074166620132069001928163426327145721368507306374757860058152588160259800084809164569812623633037201) := rfl
  have hBridge3 : q11EdgeS004G039082E0LogY = N3.frac (-63197054473) (2135826201079) := rfl
  have hInt4 : (2135826201079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2135826201079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4561753561215552940764241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-63197054473 : Int) * (-63197054473 : Int) * (4561753561215552940764241 : Int) = (3993867694063329307729 : Int) * 2135826201079 * 2135826201079 := rfl
  have hBridge8 : (q11EdgeS004G039082E0LogY * q11EdgeS004G039082E0LogY) = N3.frac (3993867694063329307729) (4561753561215552940764241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G039082E0LogY ^ 2) = (q11EdgeS004G039082E0LogY * q11EdgeS004G039082E0LogY) := pow_two q11EdgeS004G039082E0LogY
  have hBridge10 : (q11EdgeS004G039082E0LogY ^ 2) = N3.frac (3993867694063329307729) (4561753561215552940764241) := hBridge9.trans hBridge8
  have hInt11 : (1975418418795686802965975074166620132069001928163426327145721368507306374757860058152588160259800084809164569812623633037201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4561753561215552940764241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (9011372006832020854281999453914169619988912619502209822651986866573205258656415177966426976226264797282091682055743599341795920435580102856923529441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1016174678845009275801883560597749315489037921848018998662425296412244281000194387452372545323498903485429649 : Int) * (3993867694063329307729 : Int) * (9011372006832020854281999453914169619988912619502209822651986866573205258656415177966426976226264797282091682055743599341795920435580102856923529441 : Int) = (4058467221364261418698472035744159237489203452795104245334953450564567710908899429481131330691863006928824336764682250909301457121 : Int) * 1975418418795686802965975074166620132069001928163426327145721368507306374757860058152588160259800084809164569812623633037201 * 4561753561215552940764241 := rfl
  have hBridge15 : (q11EdgeS004G039082E0LogP5 * (q11EdgeS004G039082E0LogY ^ 2)) = N3.frac (4058467221364261418698472035744159237489203452795104245334953450564567710908899429481131330691863006928824336764682250909301457121) (9011372006832020854281999453914169619988912619502209822651986866573205258656415177966426976226264797282091682055743599341795920435580102856923529441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (9011372006832020854281999453914169619988912619502209822651986866573205258656415177966426976226264797282091682055743599341795920435580102856923529441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (9011372006832020854281999453914169619988912619502209822651986866573205258656415177966426976226264797282091682055743599341795920435580102856923529441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4058467221364261418698472035744159237489203452795104245334953450564567710908899429481131330691863006928824336764682250909301457121 : Int) * 9011372006832020854281999453914169619988912619502209822651986866573205258656415177966426976226264797282091682055743599341795920435580102856923529441 = (4058467221364261418698472035744159237489203452795104245334953450564567710908899429481131330691863006928824336764682250909301457121 : Int) * 9011372006832020854281999453914169619988912619502209822651986866573205258656415177966426976226264797282091682055743599341795920435580102856923529441 := rfl
  have hBridge19 : (q11EdgeS004G039082E0LogP5 * (q11EdgeS004G039082E0LogY ^ 2)) = q11EdgeS004G039082E0LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G039082E0LogY ^ 2) 5 q11EdgeS004G039082E0LogP5 q11EdgeS004G039082E0LogP6 q11EdgeS004G039082E0LogP5_exact hBridge19
def q11EdgeS004G039082E0LogPositive : QI := ⟨((1459160775753 : Rat) / 1099511627776), ((1459160775755 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G039082E0LogPositive_exact : logPos q11EdgeS004G039082E0LogArgument q11EdgeS004G039082E0LogK = q11EdgeS004G039082E0LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G039082E0LogArgument q11EdgeS004G039082E0LogK q11EdgeS004G039082E0LogDown q11EdgeS004G039082E0LogUp q11EdgeS004G039082E0LogY q11EdgeS004G039082E0LogH0 q11EdgeS004G039082E0LogP6 q11EdgeS004G039082E0LogPositive
    q11EdgeS004G039082E0LogDown_exact q11EdgeS004G039082E0LogUp_exact q11EdgeS004G039082E0LogY_exact q11EdgeS004G039082E0LogH0_exact q11EdgeS004G039082E0LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G039082E0LogDown = N3.frac (1036314573303) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G039082E0LogUp = N3.frac (129539321663) (137438953472) := rfl
  have hBridge6 : q11EdgeS004G039082E0LogY = N3.frac (-63197054473) (2135826201079) := rfl
  have hBridge7 : q11EdgeS004G039082E0LogH0 = N3.frac (978117635057274864130144272412090222182398870634249041581694256909060835353756867189341282910728809375197090154954499631542644) (977832117303864967468157661712476965374155954440896031937132077411116655505140728785531139328601041980536462057248698353414495) := rfl
  have hBridge8 : q11EdgeS004G039082E0LogP6 = N3.frac (4058467221364261418698472035744159237489203452795104245334953450564567710908899429481131330691863006928824336764682250909301457121) (9011372006832020854281999453914169619988912619502209822651986866573205258656415177966426976226264797282091682055743599341795920435580102856923529441) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1036314573303 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1036314573302 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G039082E0LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2135826201079 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2135826201078 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-63197054473 : Int) * 1 < (0 : Int) * 2135826201079 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 63197054472 rfl
  have hBridge16 : q11EdgeS004G039082E0LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G039082E0LogY) = N3.frac (63197054473) (2135826201079) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-63197054473) (2135826201079))
  have hInt18 : (2135826201079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (977832117303864967468157661712476965374155954440896031937132077411116655505140728785531139328601041980536462057248698353414495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2088479456394149013351509099514387286530377736019586371329090262255256635610848674517278434653464614144890190014176512418890883404103240105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-63197054473 : Int) * (978117635057274864130144272412090222182398870634249041581694256909060835353756867189341282910728809375197090154954499631542644 : Int) * (2088479456394149013351509099514387286530377736019586371329090262255256635610848674517278434653464614144890190014176512418890883404103240105 : Int) = (-61814153463716534063366401344975816875051734369286316740286374033513174219122256960962627461097032562214763601633751524051058901890446612 : Int) * 2135826201079 * 977832117303864967468157661712476965374155954440896031937132077411116655505140728785531139328601041980536462057248698353414495 := rfl
  have hBridge22 : (q11EdgeS004G039082E0LogY * q11EdgeS004G039082E0LogH0) = N3.frac (-61814153463716534063366401344975816875051734369286316740286374033513174219122256960962627461097032562214763601633751524051058901890446612) (2088479456394149013351509099514387286530377736019586371329090262255256635610848674517278434653464614144890190014176512418890883404103240105) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2088479456394149013351509099514387286530377736019586371329090262255256635610848674517278434653464614144890190014176512418890883404103240105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2088479456394149013351509099514387286530377736019586371329090262255256635610848674517278434653464614144890190014176512418890883404103240105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-61814153463716534063366401344975816875051734369286316740286374033513174219122256960962627461097032562214763601633751524051058901890446612 : Int) * (2088479456394149013351509099514387286530377736019586371329090262255256635610848674517278434653464614144890190014176512418890883404103240105 : Int) = (-123628306927433068126732802689951633750103468738572633480572748067026348438244513921925254922194065124429527203267503048102117803780893224 : Int) * 1 * 2088479456394149013351509099514387286530377736019586371329090262255256635610848674517278434653464614144890190014176512418890883404103240105 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G039082E0LogY * q11EdgeS004G039082E0LogH0)) = N3.frac (-123628306927433068126732802689951633750103468738572633480572748067026348438244513921925254922194065124429527203267503048102117803780893224) (2088479456394149013351509099514387286530377736019586371329090262255256635610848674517278434653464614144890190014176512418890883404103240105) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2135826201079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (9011372006832020854281999453914169619988912619502209822651986866573205258656415177966426976226264797282091682055743599341795920435580102856923529441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (19246724439861679534893627123825853436389752302211487413560351430324449838448636809268629433236608189520919921604103964894657825609225194030503056559179642466839 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (63197054473 : Int) * (4058467221364261418698472035744159237489203452795104245334953450564567710908899429481131330691863006928824336764682250909301457121 : Int) * (19246724439861679534893627123825853436389752302211487413560351430324449838448636809268629433236608189520919921604103964894657825609225194030503056559179642466839 : Int) = (256483174065442178252899598004790834423191334355671887100146609346248298230006633585397678831400643226734488044365720793251377968054110752233 : Int) * 2135826201079 * 9011372006832020854281999453914169619988912619502209822651986866573205258656415177966426976226264797282091682055743599341795920435580102856923529441 := rfl
  have hBridge32 : ((-q11EdgeS004G039082E0LogY) * q11EdgeS004G039082E0LogP6) = N3.frac (256483174065442178252899598004790834423191334355671887100146609346248298230006633585397678831400643226734488044365720793251377968054110752233) (19246724439861679534893627123825853436389752302211487413560351430324449838448636809268629433236608189520919921604103964894657825609225194030503056559179642466839) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2135826201079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2135826201079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4561753561215552940764241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-63197054473 : Int) * (-63197054473 : Int) * (4561753561215552940764241 : Int) = (3993867694063329307729 : Int) * 2135826201079 * 2135826201079 := rfl
  have hBridge37 : (q11EdgeS004G039082E0LogY * q11EdgeS004G039082E0LogY) = N3.frac (3993867694063329307729) (4561753561215552940764241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G039082E0LogY ^ 2) = (q11EdgeS004G039082E0LogY * q11EdgeS004G039082E0LogY) := pow_two q11EdgeS004G039082E0LogY
  have hBridge39 : (q11EdgeS004G039082E0LogY ^ 2) = N3.frac (3993867694063329307729) (4561753561215552940764241) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4561753561215552940764241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4561753561215552940764241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4561753561215552940764241 - (3993867694063329307729 : Int) * 1) * (4561753561215552940764241 : Int) = (4557759693521489611456512 : Int) * 1 * 4561753561215552940764241 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G039082E0LogY ^ 2)) = N3.frac (4557759693521489611456512) (4561753561215552940764241) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (19246724439861679534893627123825853436389752302211487413560351430324449838448636809268629433236608189520919921604103964894657825609225194030503056559179642466839 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4561753561215552940764241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (19229873711314997645129533696435390483013413539976261042352179842135131754653498872019939033154659262462089220506931571011830110130909499871706984274282883842048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4557759693521489611456512 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (256483174065442178252899598004790834423191334355671887100146609346248298230006633585397678831400643226734488044365720793251377968054110752233 : Int) * 4561753561215552940764241 * (19229873711314997645129533696435390483013413539976261042352179842135131754653498872019939033154659262462089220506931571011830110130909499871706984274282883842048 : Int) = (256483174065442178252899598004790834423191334355671887100146609346248298230006633585397678831400643226734488044365720793251377968054110752233 : Int) * 19246724439861679534893627123825853436389752302211487413560351430324449838448636809268629433236608189520919921604103964894657825609225194030503056559179642466839 * (4557759693521489611456512 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G039082E0LogY) * q11EdgeS004G039082E0LogP6) / ((1 : Rat) - (q11EdgeS004G039082E0LogY ^ 2))) = N3.frac (256483174065442178252899598004790834423191334355671887100146609346248298230006633585397678831400643226734488044365720793251377968054110752233) (19229873711314997645129533696435390483013413539976261042352179842135131754653498872019939033154659262462089220506931571011830110130909499871706984274282883842048) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (19229873711314997645129533696435390483013413539976261042352179842135131754653498872019939033154659262462089220506931571011830110130909499871706984274282883842048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (9614936855657498822564766848217695241506706769988130521176089921067565877326749436009969516577329631231044610253465785505915055065454749935853492137141441921024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (256483174065442178252899598004790834423191334355671887100146609346248298230006633585397678831400643226734488044365720793251377968054110752233 : Int) * (9614936855657498822564766848217695241506706769988130521176089921067565877326749436009969516577329631231044610253465785505915055065454749935853492137141441921024 : Int) = (256483174065442178252899598004790834423191334355671887100146609346248298230006633585397678831400643226734488044365720793251377968054110752233 : Int) * 1 * 19229873711314997645129533696435390483013413539976261042352179842135131754653498872019939033154659262462089220506931571011830110130909499871706984274282883842048 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G039082E0LogY) * q11EdgeS004G039082E0LogP6) / ((1 : Rat) - (q11EdgeS004G039082E0LogY ^ 2)))) = N3.frac (256483174065442178252899598004790834423191334355671887100146609346248298230006633585397678831400643226734488044365720793251377968054110752233) (9614936855657498822564766848217695241506706769988130521176089921067565877326749436009969516577329631231044610253465785505915055065454749935853492137141441921024) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS004G039082E0LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS004G039082E0LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS004G039082E0LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G039082E0LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((129539321663 : Int) * 1099511627776 - (1036314573303 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS004G039082E0LogUp - q11EdgeS004G039082E0LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1036314573303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1036314573303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (1036314573303 : Int) = (1 : Int) * 1099511627776 * (1036314573303 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G039082E0LogUp - q11EdgeS004G039082E0LogDown) / q11EdgeS004G039082E0LogDown) = N3.frac (1) (1036314573303) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (2088479456394149013351509099514387286530377736019586371329090262255256635610848674517278434653464614144890190014176512418890883404103240105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (9614936855657498822564766848217695241506706769988130521176089921067565877326749436009969516577329631231044610253465785505915055065454749935853492137141441921024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (1586464581183487305723186529955919714848606617048041535994054836976148369758913656941644970235259389153122360691821854608475984085800033739415826202628337916968960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-123628306927433068126732802689951633750103468738572633480572748067026348438244513921925254922194065124429527203267503048102117803780893224 : Int) * 9614936855657498822564766848217695241506706769988130521176089921067565877326749436009969516577329631231044610253465785505915055065454749935853492137141441921024 - (256483174065442178252899598004790834423191334355671887100146609346248298230006633585397678831400643226734488044365720793251377968054110752233 : Int) * 2088479456394149013351509099514387286530377736019586371329090262255256635610848674517278434653464614144890190014176512418890883404103240105) * (1586464581183487305723186529955919714848606617048041535994054836976148369758913656941644970235259389153122360691821854608475984085800033739415826202628337916968960 : Int) = (-93911352382026331976979601297329000278080717122607659776388721459344041668684547870649835426183548916243731835412392980015179375674407296411325126638248106030893 : Int) * 2088479456394149013351509099514387286530377736019586371329090262255256635610848674517278434653464614144890190014176512418890883404103240105 * 9614936855657498822564766848217695241506706769988130521176089921067565877326749436009969516577329631231044610253465785505915055065454749935853492137141441921024 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G039082E0LogY * q11EdgeS004G039082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS004G039082E0LogY) * q11EdgeS004G039082E0LogP6) / ((1 : Rat) - (q11EdgeS004G039082E0LogY ^ 2))))) = N3.frac (-93911352382026331976979601297329000278080717122607659776388721459344041668684547870649835426183548916243731835412392980015179375674407296411325126638248106030893) (1586464581183487305723186529955919714848606617048041535994054836976148369758913656941644970235259389153122360691821854608475984085800033739415826202628337916968960) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G039082E0LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (1586464581183487305723186529955919714848606617048041535994054836976148369758913656941644970235259389153122360691821854608475984085800033739415826202628337916968960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (151297052496288996288603451724616977200375234322361138915448650071730458236590734190144059203649462619125591344053445301864241036014560102407057400000413696000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-93911352382026331976979601297329000278080717122607659776388721459344041668684547870649835426183548916243731835412392980015179375674407296411325126638248106030893 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 1586464581183487305723186529955919714848606617048041535994054836976148369758913656941644970235259389153122360691821854608475984085800033739415826202628337916968960) * (151297052496288996288603451724616977200375234322361138915448650071730458236590734190144059203649462619125591344053445301864241036014560102407057400000413696000000000000000000000 : Int) = (200786166251093964258047851306634546467218293967552094803472994100907121141189746626056432971313207716604530436205384243673555248097579971678188321039018881621567360897525322339 : Int) * 1586464581183487305723186529955919714848606617048041535994054836976148369758913656941644970235259389153122360691821854608475984085800033739415826202628337916968960 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G039082E0LogY * q11EdgeS004G039082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS004G039082E0LogY) * q11EdgeS004G039082E0LogP6) / ((1 : Rat) - (q11EdgeS004G039082E0LogY ^ 2))))) + ((q11EdgeS004G039082E0LogK : Rat) * L2.lo)) = N3.frac (200786166251093964258047851306634546467218293967552094803472994100907121141189746626056432971313207716604530436205384243673555248097579971678188321039018881621567360897525322339) (151297052496288996288603451724616977200375234322361138915448650071730458236590734190144059203649462619125591344053445301864241036014560102407057400000413696000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (2088479456394149013351509099514387286530377736019586371329090262255256635610848674517278434653464614144890190014176512418890883404103240105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (9614936855657498822564766848217695241506706769988130521176089921067565877326749436009969516577329631231044610253465785505915055065454749935853492137141441921024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (1586464581183487305723186529955919714848606617048041535994054836976148369758913656941644970235259389153122360691821854608475984085800033739415826202628337916968960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-123628306927433068126732802689951633750103468738572633480572748067026348438244513921925254922194065124429527203267503048102117803780893224 : Int) * 9614936855657498822564766848217695241506706769988130521176089921067565877326749436009969516577329631231044610253465785505915055065454749935853492137141441921024 + (256483174065442178252899598004790834423191334355671887100146609346248298230006633585397678831400643226734488044365720793251377968054110752233 : Int) * 2088479456394149013351509099514387286530377736019586371329090262255256635610848674517278434653464614144890190014176512418890883404103240105) * (1586464581183487305723186529955919714848606617048041535994054836976148369758913656941644970235259389153122360691821854608475984085800033739415826202628337916968960 : Int) = (-93911352382026331892340153855733081454623849781026684416735581121972318925636166786387897010281359833062497821050180715192798321033719434638370397180391557794003 : Int) * 2088479456394149013351509099514387286530377736019586371329090262255256635610848674517278434653464614144890190014176512418890883404103240105 * 9614936855657498822564766848217695241506706769988130521176089921067565877326749436009969516577329631231044610253465785505915055065454749935853492137141441921024 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G039082E0LogY * q11EdgeS004G039082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS004G039082E0LogY) * q11EdgeS004G039082E0LogP6) / ((1 : Rat) - (q11EdgeS004G039082E0LogY ^ 2))))) = N3.frac (-93911352382026331892340153855733081454623849781026684416735581121972318925636166786387897010281359833062497821050180715192798321033719434638370397180391557794003) (1586464581183487305723186529955919714848606617048041535994054836976148369758913656941644970235259389153122360691821854608475984085800033739415826202628337916968960) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (1586464581183487305723186529955919714848606617048041535994054836976148369758913656941644970235259389153122360691821854608475984085800033739415826202628337916968960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1036314573303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (1586464581183487305723186529955919714848606617048041535994054836976148369758913656941644970235259389153122360691821854608475984085800033739415826202628337916968960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-93911352382026331892340153855733081454623849781026684416735581121972318925636166786387897010281359833062497821050180715192798321033719434638370397180391557794003 : Int) * 1036314573303 + (1 : Int) * 1586464581183487305723186529955919714848606617048041535994054836976148369758913656941644970235259389153122360691821854608475984085800033739415826202628337916968960) * (1586464581183487305723186529955919714848606617048041535994054836976148369758913656941644970235259389153122360691821854608475984085800033739415826202628337916968960 : Int) = (-93911352380495460261222376260324800036441756489997154187533551096533470118413828148899157334145823284580329738132538070435957549243131838382255612163455347689683 : Int) * 1586464581183487305723186529955919714848606617048041535994054836976148369758913656941644970235259389153122360691821854608475984085800033739415826202628337916968960 * 1036314573303 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G039082E0LogY * q11EdgeS004G039082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS004G039082E0LogY) * q11EdgeS004G039082E0LogP6) / ((1 : Rat) - (q11EdgeS004G039082E0LogY ^ 2))))) + ((q11EdgeS004G039082E0LogUp - q11EdgeS004G039082E0LogDown) / q11EdgeS004G039082E0LogDown)) = N3.frac (-93911352380495460261222376260324800036441756489997154187533551096533470118413828148899157334145823284580329738132538070435957549243131838382255612163455347689683) (1586464581183487305723186529955919714848606617048041535994054836976148369758913656941644970235259389153122360691821854608475984085800033739415826202628337916968960) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G039082E0LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (1586464581183487305723186529955919714848606617048041535994054836976148369758913656941644970235259389153122360691821854608475984085800033739415826202628337916968960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (151297052496288996288603451724616977200375234322361138915448650071730458236590734190144059203649462619125591344053445301864241036014560102407057400000413696000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-93911352380495460261222376260324800036441756489997154187533551096533470118413828148899157334145823284580329738132538070435957549243131838382255612163455347689683 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 1586464581183487305723186529955919714848606617048041535994054836976148369758913656941644970235259389153122360691821854608475984085800033739415826202628337916968960) * (151297052496288996288603451724616977200375234322361138915448650071730458236590734190144059203649462619125591344053445301864241036014560102407057400000413696000000000000000000000 : Int) = (200786166251239959562053488876002067262381003555843486654760109540980769081087172219976470701678536786271077452134641988261021158800754483325033326326798959157200605641373805981 : Int) * 1586464581183487305723186529955919714848606617048041535994054836976148369758913656941644970235259389153122360691821854608475984085800033739415826202628337916968960 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G039082E0LogY * q11EdgeS004G039082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS004G039082E0LogY) * q11EdgeS004G039082E0LogP6) / ((1 : Rat) - (q11EdgeS004G039082E0LogY ^ 2))))) + ((q11EdgeS004G039082E0LogUp - q11EdgeS004G039082E0LogDown) / q11EdgeS004G039082E0LogDown)) + ((q11EdgeS004G039082E0LogK : Rat) * L2.hi)) = N3.frac (200786166251239959562053488876002067262381003555843486654760109540980769081087172219976470701678536786271077452134641988261021158800754483325033326326798959157200605641373805981) (151297052496288996288603451724616977200375234322361138915448650071730458236590734190144059203649462619125591344053445301864241036014560102407057400000413696000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (151297052496288996288603451724616977200375234322361138915448650071730458236590734190144059203649462619125591344053445301864241036014560102407057400000413696000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1459160775753 : Int) * 151297052496288996288603451724616977200375234322361138915448650071730458236590734190144059203649462619125591344053445301864241036014560102407057400000413696000000000000000000000 ≤ (200786166251093964258047851306634546467218293967552094803472994100907121141189746626056432971313207716604530436205384243673555248097579971678188321039018881621567360897525322339 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15463203938606606771364516033255586483254348958613247241979828517656923233886957503312044806978323444430184256474153599255751514895820933681246965442666320870519495132985688064 rfl
  have hInt115 : (200786166251093964258047851306634546467218293967552094803472994100907121141189746626056432971313207716604530436205384243673555248097579971678188321039018881621567360897525322339 : Int) * 1099511627776 < ((1459160775753 : Int)+1) * 151297052496288996288603451724616977200375234322361138915448650071730458236590734190144059203649462619125591344053445301864241036014560102407057400000413696000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 135833848557682389517238935691361390717120885363747891673468821554073535002703776686832014396671139174695407087579291702608489521118739168725810434557747375129480504867014311935 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G039082E0LogY * q11EdgeS004G039082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS004G039082E0LogY) * q11EdgeS004G039082E0LogP6) / ((1 : Rat) - (q11EdgeS004G039082E0LogY ^ 2))))) + ((q11EdgeS004G039082E0LogK : Rat) * L2.lo))) = N3.frac (1459160775753) 1099511627776 := root129_rdn_cert (1459160775753 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (151297052496288996288603451724616977200375234322361138915448650071730458236590734190144059203649462619125591344053445301864241036014560102407057400000413696000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1459160775755 : Int)-1) * 151297052496288996288603451724616977200375234322361138915448650071730458236590734190144059203649462619125591344053445301864241036014560102407057400000413696000000000000000000000 < (200786166251239959562053488876002067262381003555843486654760109540980769081087172219976470701678536786271077452134641988261021158800754483325033326326798959157200605641373805981 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24689685797208147458743968583519295479910159653610526577530406164893894240160477010487534146285675842918176927239805381549178550297683050016589938149852196119961907057714528255 rfl
  have hInt119 : (200786166251239959562053488876002067262381003555843486654760109540980769081087172219976470701678536786271077452134641988261021158800754483325033326326798959157200605641373805981 : Int) * 1099511627776 ≤ (1459160775755 : Int) * 151297052496288996288603451724616977200375234322361138915448650071730458236590734190144059203649462619125591344053445301864241036014560102407057400000413696000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 126607366699080848829859483141097681720465074668750612337918243906836563996430257179656525057363786776207414416813639920315062485716877052390467461850561499880038092942285471744 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G039082E0LogY * q11EdgeS004G039082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS004G039082E0LogY) * q11EdgeS004G039082E0LogP6) / ((1 : Rat) - (q11EdgeS004G039082E0LogY ^ 2))))) + ((q11EdgeS004G039082E0LogUp - q11EdgeS004G039082E0LogDown) / q11EdgeS004G039082E0LogDown)) + ((q11EdgeS004G039082E0LogK : Rat) * L2.hi))) = N3.frac (1459160775755) 1099511627776 := root129_rup_cert (1459160775755 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G039082E0LogPositive.lo = N3.frac (1459160775753) (1099511627776) := rfl
  have hBridge122 : q11EdgeS004G039082E0LogPositive.hi = N3.frac (1459160775755) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1459160775753 : Int) * 1099511627776 = (1459160775753 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G039082E0LogY * q11EdgeS004G039082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS004G039082E0LogY) * q11EdgeS004G039082E0LogP6) / ((1 : Rat) - (q11EdgeS004G039082E0LogY ^ 2))))) + ((q11EdgeS004G039082E0LogK : Rat) * L2.lo))) = q11EdgeS004G039082E0LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1459160775755 : Int) * 1099511627776 = (1459160775755 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G039082E0LogY * q11EdgeS004G039082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS004G039082E0LogY) * q11EdgeS004G039082E0LogP6) / ((1 : Rat) - (q11EdgeS004G039082E0LogY ^ 2))))) + ((q11EdgeS004G039082E0LogUp - q11EdgeS004G039082E0LogDown) / q11EdgeS004G039082E0LogDown)) + ((q11EdgeS004G039082E0LogK : Rat) * L2.hi))) = q11EdgeS004G039082E0LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G039082E0LogValue : QI := ⟨((1459160775753 : Rat) / 1099511627776), ((1459160775755 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G039082E0LogValue_exact : logI q11EdgeS004G039082E0LogArgument = q11EdgeS004G039082E0LogValue := by
  refine q11LogI082_exact q11EdgeS004G039082E0LogArgument q11EdgeS004G039082E0LogK q11EdgeS004G039082E0LogPositive q11EdgeS004G039082E0LogValue q11EdgeS004G039082E0LogK_exact q11EdgeS004G039082E0LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G039082E0LogArgument = N3.frac (194013156950086977188692770170207686885078721) (51461141120558978443111987842560868025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (51461141120558978443111987842560868025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 51461141120558978443111987842560868024999999 rfl
  have hInt7 : (0 : Int) * 51461141120558978443111987842560868025000000 < (194013156950086977188692770170207686885078721 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 194013156950086977188692770170207686885078720 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G039082E0LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G039082E0LogPositive.lo = N3.frac (1459160775753) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G039082E0LogPositive.hi = N3.frac (1459160775755) (1099511627776) := rfl
  have hBridge11 : q11EdgeS004G039082E0LogValue.lo = N3.frac (1459160775753) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G039082E0LogValue.hi = N3.frac (1459160775755) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1459160775753 : Int) * 1099511627776 = (1459160775753 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G039082E0LogPositive.lo = q11EdgeS004G039082E0LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1459160775755 : Int) * 1099511627776 = (1459160775755 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS004G039082E0LogPositive.hi = q11EdgeS004G039082E0LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G039082E0AtanMagnitude : Rat := ((11705518955096909662561 : Rat) / 7549435935350000000000)
def q11EdgeS004G039082E0AtanReduced : Rat := ((7549435935350000000000 : Rat) / 11705518955096909662561)
def q11EdgeS004G039082E0AtanRatio : Rat := ((-4918813123890728987683 : Rat) / 69470383626437638650244)
def q11EdgeS004G039082E0AtanDown : Rat := ((-77850329051 : Rat) / 1099511627776)
def q11EdgeS004G039082E0AtanUp : Rat := ((-38925164525 : Rat) / 549755813888)
def q11EdgeS004G039082E0AtanIndex : Nat := 3
theorem q11EdgeS004G039082E0AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G039082E0AtanArgument = q11EdgeS004G039082E0AtanMagnitude := by
  have hBridge1 : q11EdgeS004G039082E0AtanArgument = N3.frac (11705518955096909662561) (7549435935350000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (7549435935350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7549435935349999999999 rfl
  have hInt5 : (0 : Int) * 7549435935350000000000 ≤ (11705518955096909662561 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11705518955096909662561 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G039082E0AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G039082E0AtanMagnitude = N3.frac (11705518955096909662561) (7549435935350000000000) := rfl
  have hInt8 : (7549435935350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (7549435935350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (11705518955096909662561 : Int) * 7549435935350000000000 = (11705518955096909662561 : Int) * 7549435935350000000000 := rfl
  have hBridge11 : q11EdgeS004G039082E0AtanArgument = q11EdgeS004G039082E0AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G039082E0AtanReduced_exact : q11AtanPArg082 q11EdgeS004G039082E0AtanMagnitude = q11EdgeS004G039082E0AtanReduced := by
  have hBridge1 : q11EdgeS004G039082E0AtanMagnitude = N3.frac (11705518955096909662561) (7549435935350000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (7549435935350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7549435935349999999999 rfl
  have hInt5 : (1 : Int) * 7549435935350000000000 < (11705518955096909662561 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4156083019746909662560 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G039082E0AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (7549435935350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (11705518955096909662561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (11705518955096909662561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 7549435935350000000000 * (11705518955096909662561 : Int) = (7549435935350000000000 : Int) * 1 * (11705518955096909662561 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G039082E0AtanMagnitude) = N3.frac (7549435935350000000000) (11705518955096909662561) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G039082E0AtanReduced = N3.frac (7549435935350000000000) (11705518955096909662561) := rfl
  have hInt14 : (11705518955096909662561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11705518955096909662561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7549435935350000000000 : Int) * 11705518955096909662561 = (7549435935350000000000 : Int) * 11705518955096909662561 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G039082E0AtanMagnitude) = q11EdgeS004G039082E0AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G039082E0AtanIndex_exact : atIdx q11EdgeS004G039082E0AtanReduced = q11EdgeS004G039082E0AtanIndex := by
  have hBridge1 : q11EdgeS004G039082E0AtanReduced = N3.frac (7549435935350000000000) (11705518955096909662561) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (11705518955096909662561 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11705518955096909662560 rfl
  have hInt12 : (1 : Int) * 11705518955096909662561 ≤ (7549435935350000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 48689968527703090337439 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G039082E0AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (11705518955096909662561 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11705518955096909662560 rfl
  have hInt24 : (3 : Int) * 11705518955096909662561 ≤ (7549435935350000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 25278930617509271012317 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G039082E0AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt35 : 0 < (11705518955096909662561 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11705518955096909662560 rfl
  have hInt36 : (5 : Int) * 11705518955096909662561 ≤ (7549435935350000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1867892707315451687195 rfl
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS004G039082E0AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS004G039082E0AtanIndex]
theorem q11EdgeS004G039082E0AtanRatio_exact : (q11EdgeS004G039082E0AtanReduced - (q11EdgeS004G039082E0AtanIndex : Rat) / 4) / (1 + q11EdgeS004G039082E0AtanReduced * ((q11EdgeS004G039082E0AtanIndex : Rat) / 4)) = q11EdgeS004G039082E0AtanRatio := by
  have hBridge1 : q11EdgeS004G039082E0AtanReduced = N3.frac (7549435935350000000000) (11705518955096909662561) := rfl
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS004G039082E0AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS004G039082E0AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G039082E0AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G039082E0AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (11705518955096909662561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (46822075820387638650244 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((7549435935350000000000 : Int) * 4 - (3 : Int) * 11705518955096909662561) * (46822075820387638650244 : Int) = (-4918813123890728987683 : Int) * 11705518955096909662561 * 4 := rfl
  have hBridge16 : (q11EdgeS004G039082E0AtanReduced - ((q11EdgeS004G039082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (-4918813123890728987683) (46822075820387638650244) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (11705518955096909662561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11705518955096909662561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7549435935350000000000 : Int) * (3 : Int) * (11705518955096909662561 : Int) = (5662076951512500000000 : Int) * 11705518955096909662561 * 4 := rfl
  have hBridge22 : (q11EdgeS004G039082E0AtanReduced * ((q11EdgeS004G039082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (5662076951512500000000) (11705518955096909662561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (11705518955096909662561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (11705518955096909662561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 11705518955096909662561 + (5662076951512500000000 : Int) * 1) * (11705518955096909662561 : Int) = (17367595906609409662561 : Int) * 1 * 11705518955096909662561 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G039082E0AtanReduced * ((q11EdgeS004G039082E0AtanIndex : Rat) / (4 : Rat)))) = N3.frac (17367595906609409662561) (11705518955096909662561) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (46822075820387638650244 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (11705518955096909662561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (69470383626437638650244 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (17367595906609409662561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-4918813123890728987683 : Int) * 11705518955096909662561 * (69470383626437638650244 : Int) = (-4918813123890728987683 : Int) * 46822075820387638650244 * (17367595906609409662561 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G039082E0AtanReduced - ((q11EdgeS004G039082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G039082E0AtanReduced * ((q11EdgeS004G039082E0AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-4918813123890728987683) (69470383626437638650244) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G039082E0AtanRatio = N3.frac (-4918813123890728987683) (69470383626437638650244) := rfl
  have hInt35 : (69470383626437638650244 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (69470383626437638650244 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-4918813123890728987683 : Int) * 69470383626437638650244 = (-4918813123890728987683 : Int) * 69470383626437638650244 := rfl
  have hBridge38 : ((q11EdgeS004G039082E0AtanReduced - ((q11EdgeS004G039082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G039082E0AtanReduced * ((q11EdgeS004G039082E0AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G039082E0AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G039082E0AtanDown_exact : rdn q11EdgeS004G039082E0AtanRatio = q11EdgeS004G039082E0AtanDown := by
  have hBridge1 : q11EdgeS004G039082E0AtanRatio = N3.frac (-4918813123890728987683) (69470383626437638650244) := rfl
  have hInt2 : 0 < (69470383626437638650244 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-77850329051 : Int) * 69470383626437638650244 ≤ (-4918813123890728987683 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 42325848250326916755436 rfl
  have hInt4 : (-4918813123890728987683 : Int) * 1099511627776 < ((-77850329051 : Int)+1) * 69470383626437638650244 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27144535376110721894807 rfl
  have hBridge5 : (rdn q11EdgeS004G039082E0AtanRatio) = N3.frac (-77850329051) 1099511627776 := root129_rdn_cert (-77850329051 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G039082E0AtanDown = N3.frac (-77850329051) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-77850329051 : Int) * 1099511627776 = (-77850329051 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G039082E0AtanRatio) = q11EdgeS004G039082E0AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G039082E0AtanUp_exact : rup q11EdgeS004G039082E0AtanRatio = q11EdgeS004G039082E0AtanUp := by
  have hBridge1 : q11EdgeS004G039082E0AtanRatio = N3.frac (-4918813123890728987683) (69470383626437638650244) := rfl
  have hInt2 : 0 < (69470383626437638650244 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-77850329050 : Int)-1) * 69470383626437638650244 < (-4918813123890728987683 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 42325848250326916755435 rfl
  have hInt4 : (-4918813123890728987683 : Int) * 1099511627776 ≤ (-77850329050 : Int) * 69470383626437638650244 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 27144535376110721894808 rfl
  have hBridge5 : (rup q11EdgeS004G039082E0AtanRatio) = N3.frac (-77850329050) 1099511627776 := root129_rup_cert (-77850329050 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G039082E0AtanUp = N3.frac (-38925164525) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-77850329050 : Int) * 549755813888 = (-38925164525 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G039082E0AtanRatio) = q11EdgeS004G039082E0AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G039082E0AtanH0 : Rat := ((812053506021174751640440140929255615411162029879644677848370743892477362683596197372209357933269736902495948365368382788023 : Rat) / (315 * 2 ^ 400))
def q11EdgeS004G039082E0AtanH1 : Rat := ((223606423283340460898150330876375550500875137700342911140504860568173300844257125969526915812975217 : Rat) / (315 * 2 ^ 320))
def q11EdgeS004G039082E0AtanH2 : Rat := ((110914317109040041811051412727730017435399416083854240995769710284409607463 : Rat) / (315 * 2 ^ 240))
def q11EdgeS004G039082E0AtanH3 : Rat := ((13102436774096807072459372507855346328549985476685 : Rat) / (63 * 2 ^ 160))
def q11EdgeS004G039082E0AtanH4 : Rat := ((1203967086560070922792957 : Rat) / (9 * 2 ^ 80))
def q11EdgeS004G039082E0AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G039082E0AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G039082E0AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G039082E0AtanP1 : Rat := ((6060673733348974560601 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G039082E0AtanP2 : Rat := ((36731766102106197194961178031012661021481201 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G039082E0AtanP3 : Rat := ((222619249994553277251600708314045729877950041385032494941156761801 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G039082E0AtanP4 : Rat := ((1349222640979837895456016246655293556139899587809307334492295647262855409433163996402401 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G039082E0AtanP5 : Rat := ((8177198220626237293877137428591958605299698609757984159421715163468836531451877306932872594954634033756403001 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G039082E0AtanP6 : Rat := ((49559330468137409333616488757381180035985767725383275194295296654029090113670537263186955530240561239842275050181973671744252763601 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G039082E0AtanH6_exact : hsum (-q11EdgeS004G039082E0AtanDown ^ 2) 6 0 = q11EdgeS004G039082E0AtanH6 := by
  have hBridge1 : q11EdgeS004G039082E0AtanDown = N3.frac (-77850329051) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-77850329051 : Int) * (-77850329051 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6060673733348974560601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G039082E0AtanDown * q11EdgeS004G039082E0AtanDown) = N3.frac (6060673733348974560601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G039082E0AtanDown ^ 2) = (q11EdgeS004G039082E0AtanDown * q11EdgeS004G039082E0AtanDown) := pow_two q11EdgeS004G039082E0AtanDown
  have hBridge8 : (q11EdgeS004G039082E0AtanDown ^ 2) = N3.frac (6060673733348974560601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G039082E0AtanDown ^ 2)) = N3.frac (-6060673733348974560601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6060673733348974560601) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G039082E0AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G039082E0AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G039082E0AtanH5_exact : hsum (-q11EdgeS004G039082E0AtanDown ^ 2) 5 1 = q11EdgeS004G039082E0AtanH5 := by
  have hBridge1 : q11EdgeS004G039082E0AtanDown = N3.frac (-77850329051) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-77850329051 : Int) * (-77850329051 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6060673733348974560601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G039082E0AtanDown * q11EdgeS004G039082E0AtanDown) = N3.frac (6060673733348974560601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G039082E0AtanDown ^ 2) = (q11EdgeS004G039082E0AtanDown * q11EdgeS004G039082E0AtanDown) := pow_two q11EdgeS004G039082E0AtanDown
  have hBridge8 : (q11EdgeS004G039082E0AtanDown ^ 2) = N3.frac (6060673733348974560601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G039082E0AtanDown ^ 2)) = N3.frac (-6060673733348974560601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6060673733348974560601) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G039082E0AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G039082E0AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-6060673733348974560601 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G039082E0AtanDown ^ 2)) * q11EdgeS004G039082E0AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G039082E0AtanDown ^ 2)) * q11EdgeS004G039082E0AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G039082E0AtanDown ^ 2)) * q11EdgeS004G039082E0AtanH6)) = q11EdgeS004G039082E0AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G039082E0AtanDown ^ 2) 5 0 q11EdgeS004G039082E0AtanH6 q11EdgeS004G039082E0AtanH5 q11EdgeS004G039082E0AtanH6_exact hBridge33
private theorem root158SharedFracBridge_f7f09d6a7cf8ecda : q11EdgeS004G039082E0AtanH4 = N3.frac (1203967086560070922792957) (((9 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G039082E0AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G039082E0AtanH4_exact : hsum (-q11EdgeS004G039082E0AtanDown ^ 2) 4 2 = q11EdgeS004G039082E0AtanH4 := by
  have hBridge1 : q11EdgeS004G039082E0AtanDown = N3.frac (-77850329051) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-77850329051 : Int) * (-77850329051 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6060673733348974560601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G039082E0AtanDown * q11EdgeS004G039082E0AtanDown) = N3.frac (6060673733348974560601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G039082E0AtanDown ^ 2) = (q11EdgeS004G039082E0AtanDown * q11EdgeS004G039082E0AtanDown) := pow_two q11EdgeS004G039082E0AtanDown
  have hBridge8 : (q11EdgeS004G039082E0AtanDown ^ 2) = N3.frac (6060673733348974560601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G039082E0AtanDown ^ 2)) = N3.frac (-6060673733348974560601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6060673733348974560601) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G039082E0AtanH4 = N3.frac (1203967086560070922792957) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_f7f09d6a7cf8ecda
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G039082E0AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-6060673733348974560601 : Int) * (1 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (-550970339395361323691 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G039082E0AtanDown ^ 2)) * q11EdgeS004G039082E0AtanH5) = N3.frac (-550970339395361323691) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 80 : Nat) : Int) + (-550970339395361323691 : Int) * 9) * (((9 * 2 ^ 80 : Nat) : Int) : Int) = (1203967086560070922792957 : Int) * 9 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G039082E0AtanDown ^ 2)) * q11EdgeS004G039082E0AtanH5)) = N3.frac (1203967086560070922792957) (((9 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (1203967086560070922792957 : Int) * ((9 * 2 ^ 80 : Nat) : Int) = (1203967086560070922792957 : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G039082E0AtanDown ^ 2)) * q11EdgeS004G039082E0AtanH5)) = q11EdgeS004G039082E0AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G039082E0AtanDown ^ 2) 4 1 q11EdgeS004G039082E0AtanH5 q11EdgeS004G039082E0AtanH4 q11EdgeS004G039082E0AtanH5_exact hBridge33
private theorem root158SharedFracBridge_4ee18d22721e40a7 : q11EdgeS004G039082E0AtanH3 = N3.frac (13102436774096807072459372507855346328549985476685) (((63 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G039082E0AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G039082E0AtanH3_exact : hsum (-q11EdgeS004G039082E0AtanDown ^ 2) 3 3 = q11EdgeS004G039082E0AtanH3 := by
  have hBridge1 : q11EdgeS004G039082E0AtanDown = N3.frac (-77850329051) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-77850329051 : Int) * (-77850329051 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6060673733348974560601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G039082E0AtanDown * q11EdgeS004G039082E0AtanDown) = N3.frac (6060673733348974560601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G039082E0AtanDown ^ 2) = (q11EdgeS004G039082E0AtanDown * q11EdgeS004G039082E0AtanDown) := pow_two q11EdgeS004G039082E0AtanDown
  have hBridge8 : (q11EdgeS004G039082E0AtanDown ^ 2) = N3.frac (6060673733348974560601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G039082E0AtanDown ^ 2)) = N3.frac (-6060673733348974560601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6060673733348974560601) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G039082E0AtanH3 = N3.frac (13102436774096807072459372507855346328549985476685) (((63 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_4ee18d22721e40a7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G039082E0AtanH4 = N3.frac (1203967086560070922792957) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_f7f09d6a7cf8ecda
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((9 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt23 : (-6060673733348974560601 : Int) * (1203967086560070922792957 : Int) * (((9 * 2 ^ 160 : Nat) : Int) : Int) = (-7296851697331313053398712370171549764772487157 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G039082E0AtanDown ^ 2)) * q11EdgeS004G039082E0AtanH4) = N3.frac (-7296851697331313053398712370171549764772487157) (((9 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((9 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt27 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((9 * 2 ^ 160 : Nat) : Int) + (-7296851697331313053398712370171549764772487157 : Int) * 7) * (((63 * 2 ^ 160 : Nat) : Int) : Int) = (13102436774096807072459372507855346328549985476685 : Int) * 7 * ((9 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G039082E0AtanDown ^ 2)) * q11EdgeS004G039082E0AtanH4)) = N3.frac (13102436774096807072459372507855346328549985476685) (((63 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (13102436774096807072459372507855346328549985476685 : Int) * ((63 * 2 ^ 160 : Nat) : Int) = (13102436774096807072459372507855346328549985476685 : Int) * ((63 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G039082E0AtanDown ^ 2)) * q11EdgeS004G039082E0AtanH4)) = q11EdgeS004G039082E0AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G039082E0AtanDown ^ 2) 3 2 q11EdgeS004G039082E0AtanH4 q11EdgeS004G039082E0AtanH3 q11EdgeS004G039082E0AtanH4_exact hBridge33
private theorem root158SharedFracBridge_daacdea02b9178bb : q11EdgeS004G039082E0AtanH2 = N3.frac (110914317109040041811051412727730017435399416083854240995769710284409607463) (((315 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G039082E0AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G039082E0AtanH2_exact : hsum (-q11EdgeS004G039082E0AtanDown ^ 2) 2 4 = q11EdgeS004G039082E0AtanH2 := by
  have hBridge1 : q11EdgeS004G039082E0AtanDown = N3.frac (-77850329051) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-77850329051 : Int) * (-77850329051 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6060673733348974560601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G039082E0AtanDown * q11EdgeS004G039082E0AtanDown) = N3.frac (6060673733348974560601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G039082E0AtanDown ^ 2) = (q11EdgeS004G039082E0AtanDown * q11EdgeS004G039082E0AtanDown) := pow_two q11EdgeS004G039082E0AtanDown
  have hBridge8 : (q11EdgeS004G039082E0AtanDown ^ 2) = N3.frac (6060673733348974560601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G039082E0AtanDown ^ 2)) = N3.frac (-6060673733348974560601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6060673733348974560601) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G039082E0AtanH2 = N3.frac (110914317109040041811051412727730017435399416083854240995769710284409607463) (((315 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_daacdea02b9178bb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G039082E0AtanH3 = N3.frac (13102436774096807072459372507855346328549985476685) (((63 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_4ee18d22721e40a7
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt22 : (((63 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt23 : (-6060673733348974560601 : Int) * (13102436774096807072459372507855346328549985476685 : Int) * (((63 * 2 ^ 240 : Nat) : Int) : Int) = (-79409594399634190539265963814769812346413883861950673178296079405087685 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((63 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G039082E0AtanDown ^ 2)) * q11EdgeS004G039082E0AtanH3) = N3.frac (-79409594399634190539265963814769812346413883861950673178296079405087685) (((63 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((63 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt27 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((63 * 2 ^ 240 : Nat) : Int) + (-79409594399634190539265963814769812346413883861950673178296079405087685 : Int) * 5) * (((315 * 2 ^ 240 : Nat) : Int) : Int) = (110914317109040041811051412727730017435399416083854240995769710284409607463 : Int) * 5 * ((63 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G039082E0AtanDown ^ 2)) * q11EdgeS004G039082E0AtanH3)) = N3.frac (110914317109040041811051412727730017435399416083854240995769710284409607463) (((315 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (110914317109040041811051412727730017435399416083854240995769710284409607463 : Int) * ((315 * 2 ^ 240 : Nat) : Int) = (110914317109040041811051412727730017435399416083854240995769710284409607463 : Int) * ((315 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G039082E0AtanDown ^ 2)) * q11EdgeS004G039082E0AtanH3)) = q11EdgeS004G039082E0AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G039082E0AtanDown ^ 2) 2 3 q11EdgeS004G039082E0AtanH3 q11EdgeS004G039082E0AtanH2 q11EdgeS004G039082E0AtanH3_exact hBridge33
private theorem root158SharedFracBridge_847b57e0d8234831 : q11EdgeS004G039082E0AtanH1 = N3.frac (223606423283340460898150330876375550500875137700342911140504860568173300844257125969526915812975217) (((315 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G039082E0AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G039082E0AtanH1_exact : hsum (-q11EdgeS004G039082E0AtanDown ^ 2) 1 5 = q11EdgeS004G039082E0AtanH1 := by
  have hBridge1 : q11EdgeS004G039082E0AtanDown = N3.frac (-77850329051) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-77850329051 : Int) * (-77850329051 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6060673733348974560601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G039082E0AtanDown * q11EdgeS004G039082E0AtanDown) = N3.frac (6060673733348974560601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G039082E0AtanDown ^ 2) = (q11EdgeS004G039082E0AtanDown * q11EdgeS004G039082E0AtanDown) := pow_two q11EdgeS004G039082E0AtanDown
  have hBridge8 : (q11EdgeS004G039082E0AtanDown ^ 2) = N3.frac (6060673733348974560601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G039082E0AtanDown ^ 2)) = N3.frac (-6060673733348974560601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6060673733348974560601) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G039082E0AtanH1 = N3.frac (223606423283340460898150330876375550500875137700342911140504860568173300844257125969526915812975217) (((315 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_847b57e0d8234831
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G039082E0AtanH2 = N3.frac (110914317109040041811051412727730017435399416083854240995769710284409607463) (((315 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_daacdea02b9178bb
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt23 : (-6060673733348974560601 : Int) * (110914317109040041811051412727730017435399416083854240995769710284409607463 : Int) * (((315 * 2 ^ 320 : Nat) : Int) : Int) = (-672215488355097753326948271427421532408837147105629703934508253159770362710131782884103315365263 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((315 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G039082E0AtanDown ^ 2)) * q11EdgeS004G039082E0AtanH2) = N3.frac (-672215488355097753326948271427421532408837147105629703934508253159770362710131782884103315365263) (((315 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt27 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((315 * 2 ^ 320 : Nat) : Int) + (-672215488355097753326948271427421532408837147105629703934508253159770362710131782884103315365263 : Int) * 3) * (((315 * 2 ^ 320 : Nat) : Int) : Int) = (223606423283340460898150330876375550500875137700342911140504860568173300844257125969526915812975217 : Int) * 3 * ((315 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G039082E0AtanDown ^ 2)) * q11EdgeS004G039082E0AtanH2)) = N3.frac (223606423283340460898150330876375550500875137700342911140504860568173300844257125969526915812975217) (((315 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (223606423283340460898150330876375550500875137700342911140504860568173300844257125969526915812975217 : Int) * ((315 * 2 ^ 320 : Nat) : Int) = (223606423283340460898150330876375550500875137700342911140504860568173300844257125969526915812975217 : Int) * ((315 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G039082E0AtanDown ^ 2)) * q11EdgeS004G039082E0AtanH2)) = q11EdgeS004G039082E0AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G039082E0AtanDown ^ 2) 1 4 q11EdgeS004G039082E0AtanH2 q11EdgeS004G039082E0AtanH1 q11EdgeS004G039082E0AtanH2_exact hBridge33
private theorem root158SharedFracBridge_076c38165c6ae4cb : q11EdgeS004G039082E0AtanH0 = N3.frac (812053506021174751640440140929255615411162029879644677848370743892477362683596197372209357933269736902495948365368382788023) (((315 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G039082E0AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G039082E0AtanH0_exact : hsum (-q11EdgeS004G039082E0AtanDown ^ 2) 0 6 = q11EdgeS004G039082E0AtanH0 := by
  have hBridge1 : q11EdgeS004G039082E0AtanDown = N3.frac (-77850329051) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-77850329051 : Int) * (-77850329051 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6060673733348974560601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G039082E0AtanDown * q11EdgeS004G039082E0AtanDown) = N3.frac (6060673733348974560601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G039082E0AtanDown ^ 2) = (q11EdgeS004G039082E0AtanDown * q11EdgeS004G039082E0AtanDown) := pow_two q11EdgeS004G039082E0AtanDown
  have hBridge8 : (q11EdgeS004G039082E0AtanDown ^ 2) = N3.frac (6060673733348974560601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G039082E0AtanDown ^ 2)) = N3.frac (-6060673733348974560601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6060673733348974560601) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G039082E0AtanH0 = N3.frac (812053506021174751640440140929255615411162029879644677848370743892477362683596197372209357933269736902495948365368382788023) (((315 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_076c38165c6ae4cb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G039082E0AtanH1 = N3.frac (223606423283340460898150330876375550500875137700342911140504860568173300844257125969526915812975217) (((315 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_847b57e0d8234831
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt23 : (-6060673733348974560601 : Int) * (223606423283340460898150330876375550500875137700342911140504860568173300844257125969526915812975217 : Int) * (((315 * 2 ^ 400 : Nat) : Int) : Int) = (-1355205576201454101174398251693125002695294861560728693286953417826638251708778936128928349973679999813550806047077625417 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((315 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G039082E0AtanDown ^ 2)) * q11EdgeS004G039082E0AtanH1) = N3.frac (-1355205576201454101174398251693125002695294861560728693286953417826638251708778936128928349973679999813550806047077625417) (((315 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt27 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((315 * 2 ^ 400 : Nat) : Int) + (-1355205576201454101174398251693125002695294861560728693286953417826638251708778936128928349973679999813550806047077625417 : Int) * 1) * (((315 * 2 ^ 400 : Nat) : Int) : Int) = (812053506021174751640440140929255615411162029879644677848370743892477362683596197372209357933269736902495948365368382788023 : Int) * 1 * ((315 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G039082E0AtanDown ^ 2)) * q11EdgeS004G039082E0AtanH1)) = N3.frac (812053506021174751640440140929255615411162029879644677848370743892477362683596197372209357933269736902495948365368382788023) (((315 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (812053506021174751640440140929255615411162029879644677848370743892477362683596197372209357933269736902495948365368382788023 : Int) * ((315 * 2 ^ 400 : Nat) : Int) = (812053506021174751640440140929255615411162029879644677848370743892477362683596197372209357933269736902495948365368382788023 : Int) * ((315 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G039082E0AtanDown ^ 2)) * q11EdgeS004G039082E0AtanH1)) = q11EdgeS004G039082E0AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G039082E0AtanDown ^ 2) 0 5 q11EdgeS004G039082E0AtanH1 q11EdgeS004G039082E0AtanH0 q11EdgeS004G039082E0AtanH1_exact hBridge33
theorem q11EdgeS004G039082E0AtanP0_exact : (q11EdgeS004G039082E0AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G039082E0AtanP0 := by
  have hBridge1 : q11EdgeS004G039082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G039082E0AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_76b608da54c89dd0 : q11EdgeS004G039082E0AtanP1 = N3.frac (6060673733348974560601) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G039082E0AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G039082E0AtanP1_exact : (q11EdgeS004G039082E0AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G039082E0AtanP1 := by
  have hBridge1 : q11EdgeS004G039082E0AtanP1 = N3.frac (6060673733348974560601) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_76b608da54c89dd0
  have hBridge2 : q11EdgeS004G039082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G039082E0AtanDown = N3.frac (-77850329051) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-77850329051 : Int) * (-77850329051 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6060673733348974560601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G039082E0AtanDown * q11EdgeS004G039082E0AtanDown) = N3.frac (6060673733348974560601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G039082E0AtanDown ^ 2) = (q11EdgeS004G039082E0AtanDown * q11EdgeS004G039082E0AtanDown) := pow_two q11EdgeS004G039082E0AtanDown
  have hBridge10 : (q11EdgeS004G039082E0AtanDown ^ 2) = N3.frac (6060673733348974560601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (6060673733348974560601 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6060673733348974560601 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G039082E0AtanP0 * (q11EdgeS004G039082E0AtanDown ^ 2)) = N3.frac (6060673733348974560601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6060673733348974560601 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (6060673733348974560601 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G039082E0AtanP0 * (q11EdgeS004G039082E0AtanDown ^ 2)) = q11EdgeS004G039082E0AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G039082E0AtanDown ^ 2) 0 q11EdgeS004G039082E0AtanP0 q11EdgeS004G039082E0AtanP1 q11EdgeS004G039082E0AtanP0_exact hBridge19
private theorem root158SharedFracBridge_23de2368db42b143 : q11EdgeS004G039082E0AtanP2 = N3.frac (36731766102106197194961178031012661021481201) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G039082E0AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G039082E0AtanP2_exact : (q11EdgeS004G039082E0AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G039082E0AtanP2 := by
  have hBridge1 : q11EdgeS004G039082E0AtanP2 = N3.frac (36731766102106197194961178031012661021481201) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_23de2368db42b143
  have hBridge2 : q11EdgeS004G039082E0AtanP1 = N3.frac (6060673733348974560601) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_76b608da54c89dd0
  have hBridge3 : q11EdgeS004G039082E0AtanDown = N3.frac (-77850329051) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-77850329051 : Int) * (-77850329051 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6060673733348974560601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G039082E0AtanDown * q11EdgeS004G039082E0AtanDown) = N3.frac (6060673733348974560601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G039082E0AtanDown ^ 2) = (q11EdgeS004G039082E0AtanDown * q11EdgeS004G039082E0AtanDown) := pow_two q11EdgeS004G039082E0AtanDown
  have hBridge10 : (q11EdgeS004G039082E0AtanDown ^ 2) = N3.frac (6060673733348974560601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6060673733348974560601 : Int) * (6060673733348974560601 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (36731766102106197194961178031012661021481201 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G039082E0AtanP1 * (q11EdgeS004G039082E0AtanDown ^ 2)) = N3.frac (36731766102106197194961178031012661021481201) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (36731766102106197194961178031012661021481201 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (36731766102106197194961178031012661021481201 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G039082E0AtanP1 * (q11EdgeS004G039082E0AtanDown ^ 2)) = q11EdgeS004G039082E0AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G039082E0AtanDown ^ 2) 1 q11EdgeS004G039082E0AtanP1 q11EdgeS004G039082E0AtanP2 q11EdgeS004G039082E0AtanP1_exact hBridge19
private theorem root158SharedFracBridge_ae13c29fa8b62507 : q11EdgeS004G039082E0AtanP3 = N3.frac (222619249994553277251600708314045729877950041385032494941156761801) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G039082E0AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G039082E0AtanP3_exact : (q11EdgeS004G039082E0AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G039082E0AtanP3 := by
  have hBridge1 : q11EdgeS004G039082E0AtanP3 = N3.frac (222619249994553277251600708314045729877950041385032494941156761801) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_ae13c29fa8b62507
  have hBridge2 : q11EdgeS004G039082E0AtanP2 = N3.frac (36731766102106197194961178031012661021481201) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_23de2368db42b143
  have hBridge3 : q11EdgeS004G039082E0AtanDown = N3.frac (-77850329051) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-77850329051 : Int) * (-77850329051 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6060673733348974560601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G039082E0AtanDown * q11EdgeS004G039082E0AtanDown) = N3.frac (6060673733348974560601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G039082E0AtanDown ^ 2) = (q11EdgeS004G039082E0AtanDown * q11EdgeS004G039082E0AtanDown) := pow_two q11EdgeS004G039082E0AtanDown
  have hBridge10 : (q11EdgeS004G039082E0AtanDown ^ 2) = N3.frac (6060673733348974560601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (36731766102106197194961178031012661021481201 : Int) * (6060673733348974560601 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (222619249994553277251600708314045729877950041385032494941156761801 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G039082E0AtanP2 * (q11EdgeS004G039082E0AtanDown ^ 2)) = N3.frac (222619249994553277251600708314045729877950041385032494941156761801) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (222619249994553277251600708314045729877950041385032494941156761801 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (222619249994553277251600708314045729877950041385032494941156761801 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G039082E0AtanP2 * (q11EdgeS004G039082E0AtanDown ^ 2)) = q11EdgeS004G039082E0AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G039082E0AtanDown ^ 2) 2 q11EdgeS004G039082E0AtanP2 q11EdgeS004G039082E0AtanP3 q11EdgeS004G039082E0AtanP2_exact hBridge19
private theorem root158SharedFracBridge_334af48d9c158a54 : q11EdgeS004G039082E0AtanP4 = N3.frac (1349222640979837895456016246655293556139899587809307334492295647262855409433163996402401) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G039082E0AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G039082E0AtanP4_exact : (q11EdgeS004G039082E0AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G039082E0AtanP4 := by
  have hBridge1 : q11EdgeS004G039082E0AtanP4 = N3.frac (1349222640979837895456016246655293556139899587809307334492295647262855409433163996402401) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_334af48d9c158a54
  have hBridge2 : q11EdgeS004G039082E0AtanP3 = N3.frac (222619249994553277251600708314045729877950041385032494941156761801) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_ae13c29fa8b62507
  have hBridge3 : q11EdgeS004G039082E0AtanDown = N3.frac (-77850329051) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-77850329051 : Int) * (-77850329051 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6060673733348974560601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G039082E0AtanDown * q11EdgeS004G039082E0AtanDown) = N3.frac (6060673733348974560601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G039082E0AtanDown ^ 2) = (q11EdgeS004G039082E0AtanDown * q11EdgeS004G039082E0AtanDown) := pow_two q11EdgeS004G039082E0AtanDown
  have hBridge10 : (q11EdgeS004G039082E0AtanDown ^ 2) = N3.frac (6060673733348974560601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (222619249994553277251600708314045729877950041385032494941156761801 : Int) * (6060673733348974560601 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (1349222640979837895456016246655293556139899587809307334492295647262855409433163996402401 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G039082E0AtanP3 * (q11EdgeS004G039082E0AtanDown ^ 2)) = N3.frac (1349222640979837895456016246655293556139899587809307334492295647262855409433163996402401) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1349222640979837895456016246655293556139899587809307334492295647262855409433163996402401 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (1349222640979837895456016246655293556139899587809307334492295647262855409433163996402401 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G039082E0AtanP3 * (q11EdgeS004G039082E0AtanDown ^ 2)) = q11EdgeS004G039082E0AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G039082E0AtanDown ^ 2) 3 q11EdgeS004G039082E0AtanP3 q11EdgeS004G039082E0AtanP4 q11EdgeS004G039082E0AtanP3_exact hBridge19
private theorem root158SharedFracBridge_98553529adbca8fd : q11EdgeS004G039082E0AtanP5 = N3.frac (8177198220626237293877137428591958605299698609757984159421715163468836531451877306932872594954634033756403001) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G039082E0AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G039082E0AtanP5_exact : (q11EdgeS004G039082E0AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G039082E0AtanP5 := by
  have hBridge1 : q11EdgeS004G039082E0AtanP5 = N3.frac (8177198220626237293877137428591958605299698609757984159421715163468836531451877306932872594954634033756403001) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_98553529adbca8fd
  have hBridge2 : q11EdgeS004G039082E0AtanP4 = N3.frac (1349222640979837895456016246655293556139899587809307334492295647262855409433163996402401) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_334af48d9c158a54
  have hBridge3 : q11EdgeS004G039082E0AtanDown = N3.frac (-77850329051) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-77850329051 : Int) * (-77850329051 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6060673733348974560601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G039082E0AtanDown * q11EdgeS004G039082E0AtanDown) = N3.frac (6060673733348974560601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G039082E0AtanDown ^ 2) = (q11EdgeS004G039082E0AtanDown * q11EdgeS004G039082E0AtanDown) := pow_two q11EdgeS004G039082E0AtanDown
  have hBridge10 : (q11EdgeS004G039082E0AtanDown ^ 2) = N3.frac (6060673733348974560601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1349222640979837895456016246655293556139899587809307334492295647262855409433163996402401 : Int) * (6060673733348974560601 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (8177198220626237293877137428591958605299698609757984159421715163468836531451877306932872594954634033756403001 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G039082E0AtanP4 * (q11EdgeS004G039082E0AtanDown ^ 2)) = N3.frac (8177198220626237293877137428591958605299698609757984159421715163468836531451877306932872594954634033756403001) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8177198220626237293877137428591958605299698609757984159421715163468836531451877306932872594954634033756403001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (8177198220626237293877137428591958605299698609757984159421715163468836531451877306932872594954634033756403001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G039082E0AtanP4 * (q11EdgeS004G039082E0AtanDown ^ 2)) = q11EdgeS004G039082E0AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G039082E0AtanDown ^ 2) 4 q11EdgeS004G039082E0AtanP4 q11EdgeS004G039082E0AtanP5 q11EdgeS004G039082E0AtanP4_exact hBridge19
private theorem root158SharedFracBridge_4de5761a36fae26b : q11EdgeS004G039082E0AtanP6 = N3.frac (49559330468137409333616488757381180035985767725383275194295296654029090113670537263186955530240561239842275050181973671744252763601) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G039082E0AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G039082E0AtanP6_exact : (q11EdgeS004G039082E0AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G039082E0AtanP6 := by
  have hBridge1 : q11EdgeS004G039082E0AtanP6 = N3.frac (49559330468137409333616488757381180035985767725383275194295296654029090113670537263186955530240561239842275050181973671744252763601) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_4de5761a36fae26b
  have hBridge2 : q11EdgeS004G039082E0AtanP5 = N3.frac (8177198220626237293877137428591958605299698609757984159421715163468836531451877306932872594954634033756403001) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_98553529adbca8fd
  have hBridge3 : q11EdgeS004G039082E0AtanDown = N3.frac (-77850329051) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-77850329051 : Int) * (-77850329051 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6060673733348974560601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G039082E0AtanDown * q11EdgeS004G039082E0AtanDown) = N3.frac (6060673733348974560601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G039082E0AtanDown ^ 2) = (q11EdgeS004G039082E0AtanDown * q11EdgeS004G039082E0AtanDown) := pow_two q11EdgeS004G039082E0AtanDown
  have hBridge10 : (q11EdgeS004G039082E0AtanDown ^ 2) = N3.frac (6060673733348974560601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (8177198220626237293877137428591958605299698609757984159421715163468836531451877306932872594954634033756403001 : Int) * (6060673733348974560601 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (49559330468137409333616488757381180035985767725383275194295296654029090113670537263186955530240561239842275050181973671744252763601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G039082E0AtanP5 * (q11EdgeS004G039082E0AtanDown ^ 2)) = N3.frac (49559330468137409333616488757381180035985767725383275194295296654029090113670537263186955530240561239842275050181973671744252763601) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (49559330468137409333616488757381180035985767725383275194295296654029090113670537263186955530240561239842275050181973671744252763601 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (49559330468137409333616488757381180035985767725383275194295296654029090113670537263186955530240561239842275050181973671744252763601 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G039082E0AtanP5 * (q11EdgeS004G039082E0AtanDown ^ 2)) = q11EdgeS004G039082E0AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G039082E0AtanDown ^ 2) 5 q11EdgeS004G039082E0AtanP5 q11EdgeS004G039082E0AtanP6 q11EdgeS004G039082E0AtanP5_exact hBridge19
def q11EdgeS004G039082E0AtanSeries : QI := ⟨((-993546284799176419764893131221875128722650678617287344566460296433221659956938449593257605703336999898071390187832223230404138303845842872582369336420726802889 : Rat) / (4095 * 2 ^ 520)), ((-993546284786390428778932913233639234091607733734055208388902937985872662383146928293689391998083160277295905682852295505746260001150685849670262202093094762039 : Rat) / (4095 * 2 ^ 520))⟩
def q11EdgeS004G039082E0AtanShifted : QI := ⟨((767831326494593366385127177483229855411862108132587108638799722025693469399558055197591911564076005286877581810973581031878465393551628135482048428108878519433773302059702919 : Rat) / (390529632568359375 * 2 ^ 520)), ((767831326495812733507778839470282135649295387815638340861348829312565609845222144899459073636568656309549894105860575958900816896949494773641143658665085400866902166627083641 : Rat) / (390529632568359375 * 2 ^ 520))⟩
def q11EdgeS004G039082E0AtanPositive : QI := ⟨((1337748035182414260126127399426572269526107595269082255310267745839490495080659823519505103427057466552875271893944250805665475417571604808822835612118091339449908718113462919 : Rat) / (390529632568359375 * 2 ^ 520)), ((1337748035183633627255481328683291900242392880856387996796980427715635810682790952297549099447688688726671079702868534494454267406720650692373303175451998563159727742920091001 : Rat) / (390529632568359375 * 2 ^ 520))⟩
def q11EdgeS004G039082E0AtanValue : QI := ⟨((1097292498595 : Rat) / 1099511627776), ((1097292498597 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_ef25fc6f26891c91 : q11EdgeS004G039082E0AtanSeries.lo = N3.frac (-993546284799176419764893131221875128722650678617287344566460296433221659956938449593257605703336999898071390187832223230404138303845842872582369336420726802889) (((4095 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G039082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6c65e3b05a74ae2d : q11EdgeS004G039082E0AtanSeries.hi = N3.frac (-993546284786390428778932913233639234091607733734055208388902937985872662383146928293689391998083160277295905682852295505746260001150685849670262202093094762039) (((4095 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G039082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G039082E0AtanSeries_exact : atser q11EdgeS004G039082E0AtanRatio = q11EdgeS004G039082E0AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G039082E0AtanRatio q11EdgeS004G039082E0AtanDown q11EdgeS004G039082E0AtanUp q11EdgeS004G039082E0AtanH0 q11EdgeS004G039082E0AtanP6 q11EdgeS004G039082E0AtanSeries
    q11EdgeS004G039082E0AtanDown_exact q11EdgeS004G039082E0AtanUp_exact q11EdgeS004G039082E0AtanH0_exact q11EdgeS004G039082E0AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G039082E0AtanDown = N3.frac (-77850329051) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G039082E0AtanUp = N3.frac (-38925164525) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G039082E0AtanH0 = N3.frac (812053506021174751640440140929255615411162029879644677848370743892477362683596197372209357933269736902495948365368382788023) (((315 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_076c38165c6ae4cb
  have hBridge7 : q11EdgeS004G039082E0AtanP6 = N3.frac (49559330468137409333616488757381180035985767725383275194295296654029090113670537263186955530240561239842275050181973671744252763601) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_4de5761a36fae26b
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-77850329051 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 77850329050 rfl
  have hBridge11 : q11EdgeS004G039082E0AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt14 : (((315 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt15 : (-77850329051 : Int) * (812053506021174751640440140929255615411162029879644677848370743892477362683596197372209357933269736902495948365368382788023 : Int) * (((315 * 2 ^ 440 : Nat) : Int) : Int) = (-63218632650766664188781467009811362572248470684407432097456553096271011248486632365438840037966486318199507083438234172879315331756173 : Int) * 1099511627776 * ((315 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G039082E0AtanDown * q11EdgeS004G039082E0AtanH0) = N3.frac (-63218632650766664188781467009811362572248470684407432097456553096271011248486632365438840037966486318199507083438234172879315331756173) (((315 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS004G039082E0AtanDown) = N3.frac (77850329051) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-77850329051) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (77850329051 : Int) * (49559330468137409333616488757381180035985767725383275194295296654029090113670537263186955530240561239842275050181973671744252763601 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (3858210184491747187704722285601366970836164038573943778967974802577823970275382319343061476960131873708637643997114187773908738764453965672651 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS004G039082E0AtanDown) * q11EdgeS004G039082E0AtanP6) = N3.frac (3858210184491747187704722285601366970836164038573943778967974802577823970275382319343061476960131873708637643997114187773908738764453965672651) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (3858210184491747187704722285601366970836164038573943778967974802577823970275382319343061476960131873708637643997114187773908738764453965672651 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (3858210184491747187704722285601366970836164038573943778967974802577823970275382319343061476960131873708637643997114187773908738764453965672651 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS004G039082E0AtanDown) * q11EdgeS004G039082E0AtanP6) / (13 : Rat)) = N3.frac (3858210184491747187704722285601366970836164038573943778967974802577823970275382319343061476960131873708637643997114187773908738764453965672651) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((315 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt33 : ((-63218632650766664188781467009811362572248470684407432097456553096271011248486632365438840037966486318199507083438234172879315331756173 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (3858210184491747187704722285601366970836164038573943778967974802577823970275382319343061476960131873708637643997114187773908738764453965672651 : Int) * ((315 * 2 ^ 440 : Nat) : Int)) * (((4095 * 2 ^ 520 : Nat) : Int) : Int) = (-993546284799176419764893131221875128722650678617287344566460296433221659956938449593257605703336999898071390187832223230404138303845842872582369336420726802889 : Int) * ((315 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS004G039082E0AtanDown * q11EdgeS004G039082E0AtanH0) - (((-q11EdgeS004G039082E0AtanDown) * q11EdgeS004G039082E0AtanP6) / (13 : Rat))) = N3.frac (-993546284799176419764893131221875128722650678617287344566460296433221659956938449593257605703336999898071390187832223230404138303845842872582369336420726802889) (((4095 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((315 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt38 : ((-63218632650766664188781467009811362572248470684407432097456553096271011248486632365438840037966486318199507083438234172879315331756173 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (3858210184491747187704722285601366970836164038573943778967974802577823970275382319343061476960131873708637643997114187773908738764453965672651 : Int) * ((315 * 2 ^ 440 : Nat) : Int)) * (((4095 * 2 ^ 520 : Nat) : Int) : Int) = (-993546284799173989092476901421146874747610749756095717783115994848640910132812825564156332212475813769340905304751786788688420121907545310076947730422353032759 : Int) * ((315 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS004G039082E0AtanDown * q11EdgeS004G039082E0AtanH0) + (((-q11EdgeS004G039082E0AtanDown) * q11EdgeS004G039082E0AtanP6) / (13 : Rat))) = N3.frac (-993546284799173989092476901421146874747610749756095717783115994848640910132812825564156332212475813769340905304751786788688420121907545310076947730422353032759) (((4095 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-38925164525 : Int) * 1099511627776 - (-77850329051 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS004G039082E0AtanUp - q11EdgeS004G039082E0AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt48 : ((-993546284799173989092476901421146874747610749756095717783115994848640910132812825564156332212475813769340905304751786788688420121907545310076947730422353032759 : Int) * 1099511627776 + (1 : Int) * ((4095 * 2 ^ 520 : Nat) : Int)) * (((4095 * 2 ^ 520 : Nat) : Int) : Int) = (-993546284786390428778932913233639234091607733734055208388902937985872662383146928293689391998083160277295905682852295505746260001150685849670262202093094762039 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS004G039082E0AtanDown * q11EdgeS004G039082E0AtanH0) + (((-q11EdgeS004G039082E0AtanDown) * q11EdgeS004G039082E0AtanP6) / (13 : Rat))) + (q11EdgeS004G039082E0AtanUp - q11EdgeS004G039082E0AtanDown)) = N3.frac (-993546284786390428778932913233639234091607733734055208388902937985872662383146928293689391998083160277295905682852295505746260001150685849670262202093094762039) (((4095 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS004G039082E0AtanSeries.lo = N3.frac (-993546284799176419764893131221875128722650678617287344566460296433221659956938449593257605703336999898071390187832223230404138303845842872582369336420726802889) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ef25fc6f26891c91
  have hBridge53 : q11EdgeS004G039082E0AtanSeries.hi = N3.frac (-993546284786390428778932913233639234091607733734055208388902937985872662383146928293689391998083160277295905682852295505746260001150685849670262202093094762039) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6c65e3b05a74ae2d
  have hInt54 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt55 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt56 : (-993546284799176419764893131221875128722650678617287344566460296433221659956938449593257605703336999898071390187832223230404138303845842872582369336420726802889 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) = (-993546284799176419764893131221875128722650678617287344566460296433221659956938449593257605703336999898071390187832223230404138303845842872582369336420726802889 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS004G039082E0AtanDown * q11EdgeS004G039082E0AtanH0) - (((-q11EdgeS004G039082E0AtanDown) * q11EdgeS004G039082E0AtanP6) / (13 : Rat))) = q11EdgeS004G039082E0AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt59 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt60 : (-993546284786390428778932913233639234091607733734055208388902937985872662383146928293689391998083160277295905682852295505746260001150685849670262202093094762039 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) = (-993546284786390428778932913233639234091607733734055208388902937985872662383146928293689391998083160277295905682852295505746260001150685849670262202093094762039 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS004G039082E0AtanDown * q11EdgeS004G039082E0AtanH0) + (((-q11EdgeS004G039082E0AtanDown) * q11EdgeS004G039082E0AtanP6) / (13 : Rat))) + (q11EdgeS004G039082E0AtanUp - q11EdgeS004G039082E0AtanDown)) = q11EdgeS004G039082E0AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_b64b7260ef3b90c7 : q11EdgeS004G039082E0AtanShifted.lo = N3.frac (767831326494593366385127177483229855411862108132587108638799722025693469399558055197591911564076005286877581810973581031878465393551628135482048428108878519433773302059702919) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G039082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_cbbab3ecc8092d83 : q11EdgeS004G039082E0AtanShifted.hi = N3.frac (767831326495812733507778839470282135649295387815638340861348829312565609845222144899459073636568656309549894105860575958900816896949494773641143658665085400866902166627083641) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G039082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G039082E0AtanShifted_exact : atanS q11EdgeS004G039082E0AtanReduced = q11EdgeS004G039082E0AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G039082E0AtanReduced q11EdgeS004G039082E0AtanRatio q11EdgeS004G039082E0AtanIndex q11EdgeS004G039082E0AtanSeries q11EdgeS004G039082E0AtanShifted
    q11EdgeS004G039082E0AtanIndex_exact q11EdgeS004G039082E0AtanRatio_exact q11EdgeS004G039082E0AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G039082E0AtanSeries.lo = N3.frac (-993546284799176419764893131221875128722650678617287344566460296433221659956938449593257605703336999898071390187832223230404138303845842872582369336420726802889) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ef25fc6f26891c91
  have hBridge9 : q11EdgeS004G039082E0AtanSeries.hi = N3.frac (-993546284786390428778932913233639234091607733734055208388902937985872662383146928293689391998083160277295905682852295505746260001150685849670262202093094762039) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6c65e3b05a74ae2d
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt12 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt13 : ((643501108793284386802 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) + (-993546284799176419764893131221875128722650678617287344566460296433221659956938449593257605703336999898071390187832223230404138303845842872582369336420726802889 : Int) * 1000000000000000000000) * (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) = (767831326494593366385127177483229855411862108132587108638799722025693469399558055197591911564076005286877581810973581031878465393551628135482048428108878519433773302059702919 : Int) * 1000000000000000000000 * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS004G039082E0AtanSeries.lo) = N3.frac (767831326494593366385127177483229855411862108132587108638799722025693469399558055197591911564076005286877581810973581031878465393551628135482048428108878519433773302059702919) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt17 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt18 : ((643501108793284386803 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) + (-993546284786390428778932913233639234091607733734055208388902937985872662383146928293689391998083160277295905682852295505746260001150685849670262202093094762039 : Int) * 1000000000000000000000) * (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) = (767831326495812733507778839470282135649295387815638340861348829312565609845222144899459073636568656309549894105860575958900816896949494773641143658665085400866902166627083641 : Int) * 1000000000000000000000 * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS004G039082E0AtanSeries.hi) = N3.frac (767831326495812733507778839470282135649295387815638340861348829312565609845222144899459073636568656309549894105860575958900816896949494773641143658665085400866902166627083641) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G039082E0AtanShifted.lo = N3.frac (767831326494593366385127177483229855411862108132587108638799722025693469399558055197591911564076005286877581810973581031878465393551628135482048428108878519433773302059702919) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b64b7260ef3b90c7
  have hBridge21 : q11EdgeS004G039082E0AtanShifted.hi = N3.frac (767831326495812733507778839470282135649295387815638340861348829312565609845222144899459073636568656309549894105860575958900816896949494773641143658665085400866902166627083641) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cbbab3ecc8092d83
  have hInt22 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt23 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt24 : (767831326494593366385127177483229855411862108132587108638799722025693469399558055197591911564076005286877581810973581031878465393551628135482048428108878519433773302059702919 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) = (767831326494593366385127177483229855411862108132587108638799722025693469399558055197591911564076005286877581810973581031878465393551628135482048428108878519433773302059702919 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS004G039082E0AtanSeries.lo) = q11EdgeS004G039082E0AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt27 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt28 : (767831326495812733507778839470282135649295387815638340861348829312565609845222144899459073636568656309549894105860575958900816896949494773641143658665085400866902166627083641 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) = (767831326495812733507778839470282135649295387815638340861348829312565609845222144899459073636568656309549894105860575958900816896949494773641143658665085400866902166627083641 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS004G039082E0AtanSeries.hi) = q11EdgeS004G039082E0AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G039082E0AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_3598301e47ea44cf : q11EdgeS004G039082E0AtanPositive.lo = N3.frac (1337748035182414260126127399426572269526107595269082255310267745839490495080659823519505103427057466552875271893944250805665475417571604808822835612118091339449908718113462919) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G039082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0621bda06088b4a3 : q11EdgeS004G039082E0AtanPositive.hi = N3.frac (1337748035183633627255481328683291900242392880856387996796980427715635810682790952297549099447688688726671079702868534494454267406720650692373303175451998563159727742920091001) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G039082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G039082E0AtanPositive_exact : atanP q11EdgeS004G039082E0AtanMagnitude = q11EdgeS004G039082E0AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G039082E0AtanMagnitude q11EdgeS004G039082E0AtanReduced q11EdgeS004G039082E0AtanShifted q11EdgeS004G039082E0AtanPositive
    q11EdgeS004G039082E0AtanReduced_exact q11EdgeS004G039082E0AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G039082E0AtanMagnitude = N3.frac (11705518955096909662561) (7549435935350000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (7549435935350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7549435935349999999999 rfl
  have hInt7 : (1 : Int) * 7549435935350000000000 < (11705518955096909662561 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4156083019746909662560 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G039082E0AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G039082E0AtanShifted.lo = N3.frac (767831326494593366385127177483229855411862108132587108638799722025693469399558055197591911564076005286877581810973581031878465393551628135482048428108878519433773302059702919) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b64b7260ef3b90c7
  have hBridge24 : q11EdgeS004G039082E0AtanShifted.hi = N3.frac (767831326495812733507778839470282135649295387815638340861348829312565609845222144899459073636568656309549894105860575958900816896949494773641143658665085400866902166627083641) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cbbab3ecc8092d83
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt32 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt33 : ((157079632679489661923 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) - (767831326495812733507778839470282135649295387815638340861348829312565609845222144899459073636568656309549894105860575958900816896949494773641143658665085400866902166627083641 : Int) * 100000000000000000000) * (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) = (1337748035182414260126127399426572269526107595269082255310267745839490495080659823519505103427057466552875271893944250805665475417571604808822835612118091339449908718113462919 : Int) * 100000000000000000000 * ((390529632568359375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G039082E0AtanShifted.hi) = N3.frac (1337748035182414260126127399426572269526107595269082255310267745839490495080659823519505103427057466552875271893944250805665475417571604808822835612118091339449908718113462919) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt42 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt43 : ((314159265358979323847 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) - (767831326494593366385127177483229855411862108132587108638799722025693469399558055197591911564076005286877581810973581031878465393551628135482048428108878519433773302059702919 : Int) * 200000000000000000000) * (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) = (1337748035183633627255481328683291900242392880856387996796980427715635810682790952297549099447688688726671079702868534494454267406720650692373303175451998563159727742920091001 : Int) * 200000000000000000000 * ((390529632568359375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G039082E0AtanShifted.lo) = N3.frac (1337748035183633627255481328683291900242392880856387996796980427715635810682790952297549099447688688726671079702868534494454267406720650692373303175451998563159727742920091001) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G039082E0AtanPositive.lo = N3.frac (1337748035182414260126127399426572269526107595269082255310267745839490495080659823519505103427057466552875271893944250805665475417571604808822835612118091339449908718113462919) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3598301e47ea44cf
  have hBridge46 : q11EdgeS004G039082E0AtanPositive.hi = N3.frac (1337748035183633627255481328683291900242392880856387996796980427715635810682790952297549099447688688726671079702868534494454267406720650692373303175451998563159727742920091001) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0621bda06088b4a3
  have hInt47 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt48 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt49 : (1337748035182414260126127399426572269526107595269082255310267745839490495080659823519505103427057466552875271893944250805665475417571604808822835612118091339449908718113462919 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) = (1337748035182414260126127399426572269526107595269082255310267745839490495080659823519505103427057466552875271893944250805665475417571604808822835612118091339449908718113462919 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G039082E0AtanShifted.hi) = q11EdgeS004G039082E0AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt52 : (((390529632568359375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt53 : (1337748035183633627255481328683291900242392880856387996796980427715635810682790952297549099447688688726671079702868534494454267406720650692373303175451998563159727742920091001 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) = (1337748035183633627255481328683291900242392880856387996796980427715635810682790952297549099447688688726671079702868534494454267406720650692373303175451998563159727742920091001 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G039082E0AtanShifted.lo) = q11EdgeS004G039082E0AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G039082E0AtanValue_exact : atanI q11EdgeS004G039082E0AtanArgument = q11EdgeS004G039082E0AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G039082E0AtanArgument q11EdgeS004G039082E0AtanMagnitude q11EdgeS004G039082E0AtanPositive q11EdgeS004G039082E0AtanValue
    q11EdgeS004G039082E0AtanMagnitude_exact q11EdgeS004G039082E0AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G039082E0AtanArgument = N3.frac (11705518955096909662561) (7549435935350000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (7549435935350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7549435935349999999999 rfl
  have hInt7 : (0 : Int) * 7549435935350000000000 ≤ (11705518955096909662561 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11705518955096909662561 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G039082E0AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G039082E0AtanPositive.lo = N3.frac (1337748035182414260126127399426572269526107595269082255310267745839490495080659823519505103427057466552875271893944250805665475417571604808822835612118091339449908718113462919) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3598301e47ea44cf
  have hBridge10 : q11EdgeS004G039082E0AtanPositive.hi = N3.frac (1337748035183633627255481328683291900242392880856387996796980427715635810682790952297549099447688688726671079702868534494454267406720650692373303175451998563159727742920091001) (((390529632568359375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0621bda06088b4a3
  have hInt11 : 0 < ((390529632568359375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt12 : (1097292498595 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) ≤ (1337748035182414260126127399426572269526107595269082255310267745839490495080659823519505103427057466552875271893944250805665475417571604808822835612118091339449908718113462919 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 606887954215574829239642800828431433582976772070233022452713266738125432158798753373094851804328487353831711692929181379743461390173919165092232445325459067547149929906438144 rfl
  have hInt13 : (1337748035182414260126127399426572269526107595269082255310267745839490495080659823519505103427057466552875271893944250805665475417571604808822835612118091339449908718113462919 : Int) * 1099511627776 < ((1097292498595 : Int)+1) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 733565499717895266530758380022470419249738145784402008840694548497241357468915476851604251003129264999456385457306667698531005165366149290245799602524012932452850070093561855 rfl
  have hBridge14 : (rdn q11EdgeS004G039082E0AtanPositive.lo) = N3.frac (1097292498595) 1099511627776 := root129_rdn_cert (1097292498595 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((390529632568359375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 390529632568359375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt16 : ((1097292498597 : Int)-1) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) < (1337748035183633627255481328683291900242392880856387996796980427715635810682790952297549099447688688726671079702868534494454267406720650692373303175451998563159727742920091001 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 607142837534591841746592574893972768845829838461713116022295033519205619878516397136297320315404551635734752737663814155405363334520583516906905352824084507055716003559243775 rfl
  have hInt17 : (1337748035183633627255481328683291900242392880856387996796980427715635810682790952297549099447688688726671079702868534494454267406720650692373303175451998563159727742920091001 : Int) * 1099511627776 ≤ (1097292498597 : Int) * ((390529632568359375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 733310616398878254023808605956929083986885079392921915271112781716161169749197833088401782492053200717553344412572034922869103221019484938431126695025387492944283996440756224 rfl
  have hBridge18 : (rup q11EdgeS004G039082E0AtanPositive.hi) = N3.frac (1097292498597) 1099511627776 := root129_rup_cert (1097292498597 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G039082E0AtanValue.lo = N3.frac (1097292498595) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G039082E0AtanValue.hi = N3.frac (1097292498597) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1097292498595 : Int) * 1099511627776 = (1097292498595 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G039082E0AtanPositive.lo) = q11EdgeS004G039082E0AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1097292498597 : Int) * 1099511627776 = (1097292498597 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G039082E0AtanPositive.hi) = q11EdgeS004G039082E0AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G039082E0 : EV := ⟨⟨((551142950707 : Rat) / 1099511627776), ((68892868839 : Rat) / 137438953472)⟩, ⟨((1459160775753 : Rat) / 2199023255552), ((1459160775755 : Rat) / 2199023255552)⟩, ⟨((1097292498595 : Rat) / 1099511627776), ((1097292498597 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G039082E0AtU_exact : edge q11EdgeS004G039082E0U q11EdgeS004G039082Y = q11EdgeS004G039082E0 := by
  refine q11Edge082_exact q11EdgeS004G039082E0U q11EdgeS004G039082Y q11EdgeS004G039082E0LogArgument q11EdgeS004G039082E0AtanArgument q11EdgeS004G039082E0LogValue q11EdgeS004G039082E0AtanValue q11EdgeS004G039082E0
    q11EdgeS004G039082E0LogArgument_exact q11EdgeS004G039082E0AtanArgument_exact q11EdgeS004G039082E0LogValue_exact q11EdgeS004G039082E0AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G039082E0U = N3.frac (11705518955096909662561) (7173642109874103445000) := rfl
  have hBridge5 : q11EdgeS004G039082Y = N3.frac (1509887187070000000) (1434728421974820689) := rfl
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
  have hInt17 : 0 < (7173642109874103445000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7173642109874103444999 rfl
  have hInt18 : (0 : Int) * 7173642109874103445000 ≤ (11705518955096909662561 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11705518955096909662561 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G039082E0U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1434728421974820689 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1434728421974820688 rfl
  have hInt22 : (0 : Int) * 1434728421974820689 ≤ (1509887187070000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1509887187070000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G039082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G039082E0LogValue.lo = N3.frac (1459160775753) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G039082E0LogValue.hi = N3.frac (1459160775755) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1459160775753 : Int) * (2199023255552 : Int) = (1459160775753 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G039082E0LogValue.lo) = N3.frac (1459160775753) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1459160775755 : Int) * (2199023255552 : Int) = (1459160775755 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G039082E0LogValue.hi) = N3.frac (1459160775755) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G039082E0AtanValue.lo = N3.frac (1097292498595) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G039082E0AtanValue.hi = N3.frac (1097292498597) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1459160775753 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-739862479799 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G039082E0LogValue.lo) - (1 : Rat)) = N3.frac (-739862479799) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (7173642109874103445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (15775005826620269042481118576640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (11705518955096909662561 : Int) * (-739862479799 : Int) * (15775005826620269042481118576640000 : Int) = (-8660474281452198913303865769105239 : Int) * 7173642109874103445000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G039082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G039082E0LogValue.lo) - (1 : Rat))) = N3.frac (-8660474281452198913303865769105239) (15775005826620269042481118576640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1434728421974820689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (12324223302047085189438373888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (1509887187070000000 : Int) * (1097292498595 : Int) * (12324223302047085189438373888 : Int) = (12943655344504816227864453125 : Int) * 1434728421974820689 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G039082Y * q11EdgeS004G039082E0AtanValue.lo) = N3.frac (12943655344504816227864453125) (12324223302047085189438373888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (15775005826620269042481118576640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (12324223302047085189438373888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (15775005826620269042481118576640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-8660474281452198913303865769105239 : Int) * 12324223302047085189438373888 + (12943655344504816227864453125 : Int) * 15775005826620269042481118576640000) * (15775005826620269042481118576640000 : Int) = (7907404559513965858362634230894761 : Int) * 15775005826620269042481118576640000 * 12324223302047085189438373888 := rfl
  have hBridge57 : ((q11EdgeS004G039082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G039082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS004G039082Y * q11EdgeS004G039082E0AtanValue.lo)) = N3.frac (7907404559513965858362634230894761) (15775005826620269042481118576640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1459160775755 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-739862479797 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G039082E0LogValue.hi) - (1 : Rat)) = N3.frac (-739862479797) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (7173642109874103445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (15775005826620269042481118576640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (11705518955096909662561 : Int) * (-739862479797 : Int) * (15775005826620269042481118576640000 : Int) = (-8660474281428787875393671949780117 : Int) * 7173642109874103445000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS004G039082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G039082E0LogValue.hi) - (1 : Rat))) = N3.frac (-8660474281428787875393671949780117) (15775005826620269042481118576640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1434728421974820689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (12324223302047085189438373888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (1509887187070000000 : Int) * (1097292498597 : Int) * (12324223302047085189438373888 : Int) = (12943655344528408215162421875 : Int) * 1434728421974820689 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G039082Y * q11EdgeS004G039082E0AtanValue.hi) = N3.frac (12943655344528408215162421875) (12324223302047085189438373888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (15775005826620269042481118576640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (12324223302047085189438373888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (15775005826620269042481118576640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-8660474281428787875393671949780117 : Int) * 12324223302047085189438373888 + (12943655344528408215162421875 : Int) * 15775005826620269042481118576640000) * (15775005826620269042481118576640000 : Int) = (7907404559567574640014228050219883 : Int) * 15775005826620269042481118576640000 * 12324223302047085189438373888 := rfl
  have hBridge77 : ((q11EdgeS004G039082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G039082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS004G039082Y * q11EdgeS004G039082E0AtanValue.hi)) = N3.frac (7907404559567574640014228050219883) (15775005826620269042481118576640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (15775005826620269042481118576640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (551142950707 : Int) * 15775005826620269042481118576640000 ≤ (7907404559513965858362634230894761 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10952139046339800643074974376001536 rfl
  have hInt80 : (7907404559513965858362634230894761 : Int) * 1099511627776 < ((551142950707 : Int)+1) * 15775005826620269042481118576640000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4822866780280468399406144200638463 rfl
  have hBridge81 : (rdn ((q11EdgeS004G039082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G039082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS004G039082Y * q11EdgeS004G039082E0AtanValue.lo))) = N3.frac (551142950707) 1099511627776 := root129_rdn_cert (551142950707 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (15775005826620269042481118576640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((551142950712 : Int)-1) * 15775005826620269042481118576640000 < (7907404559567574640014228050219883 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6795594516690806464096236059230207 rfl
  have hInt84 : (7907404559567574640014228050219883 : Int) * 1099511627776 ≤ (551142950712 : Int) * 15775005826620269042481118576640000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8979411309929462578384882517409792 rfl
  have hBridge85 : (rup ((q11EdgeS004G039082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G039082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS004G039082Y * q11EdgeS004G039082E0AtanValue.hi))) = N3.frac (551142950712) 1099511627776 := root129_rup_cert (551142950712 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G039082E0.g.lo = N3.frac (551142950707) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (551142950707 : Int) * 1099511627776 = (551142950707 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G039082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G039082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS004G039082Y * q11EdgeS004G039082E0AtanValue.lo))) = q11EdgeS004G039082E0.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G039082E0.g.hi = N3.frac (68892868839) (137438953472) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (551142950712 : Int) * 137438953472 = (68892868839 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G039082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G039082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS004G039082Y * q11EdgeS004G039082E0AtanValue.hi))) = q11EdgeS004G039082E0.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G039082E0.l.lo = N3.frac (1459160775753) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1459160775753 : Int) * 2199023255552 = (1459160775753 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G039082E0LogValue.lo) = q11EdgeS004G039082E0.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G039082E0.l.hi = N3.frac (1459160775755) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1459160775755 : Int) * 2199023255552 = (1459160775755 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G039082E0LogValue.hi) = q11EdgeS004G039082E0.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G039082E0.a.lo = N3.frac (1097292498595) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1097292498595 : Int) * 1099511627776 = (1097292498595 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G039082E0AtanValue.lo = q11EdgeS004G039082E0.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G039082E0.a.hi = N3.frac (1097292498597) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1097292498597 : Int) * 1099511627776 = (1097292498597 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G039082E0AtanValue.hi = q11EdgeS004G039082E0.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G039082E0_exact : edge (q11EdgeS004G039082X) q11EdgeS004G039082Y = q11EdgeS004G039082E0 := by
  rw [q11EdgeS004G039082E0U_exact]
  exact q11EdgeS004G039082E0AtU_exact

end Li2Lean.P0.Q11Data
end
