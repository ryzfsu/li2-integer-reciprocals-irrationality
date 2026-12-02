/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G014.Coordinates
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
def q11EdgeS004G014082P02U : Rat := ((9139517910401486274541 : Rat) / 5603632866192731045000)
def q11EdgeS004G014082P02LogArgument : Rat := ((99358343202556054459156984287264811224760681 : Rat) / 31400701299075361992158195195706792025000000)
def q11EdgeS004G014082P02AtanArgument : Rat := ((9139517910401486274541 : Rat) / 3978386050650000000000)
theorem q11EdgeS004G014082P02U_exact : q11EdgeS004G014082X - pinnedEdge 2 = q11EdgeS004G014082P02U := by
  have hBridge1 : q11EdgeS004G014082X = N3.frac (11941334343497851797041) (5603632866192731045000) := rfl
  have hBridge2 : pinnedEdge 2 = N3.frac (16) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5603632866192731045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5603632866192731045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11941334343497851797041 : Int) * 32 - (16 : Int) * 5603632866192731045000) * (5603632866192731045000 : Int) = (9139517910401486274541 : Int) * 5603632866192731045000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G014082X - pinnedEdge 2) = N3.frac (9139517910401486274541) (5603632866192731045000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G014082P02U = N3.frac (9139517910401486274541) (5603632866192731045000) := rfl
  have hInt9 : (5603632866192731045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5603632866192731045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (9139517910401486274541 : Int) * 5603632866192731045000 = (9139517910401486274541 : Int) * 5603632866192731045000 := rfl
  have hBridge12 : (q11EdgeS004G014082X - pinnedEdge 2) = q11EdgeS004G014082P02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G014082P02LogArgument_exact : q11EdgeS004G014082P02U ^ 2 + q11EdgeS004G014082Y ^ 2 = q11EdgeS004G014082P02LogArgument := by
  have hBridge1 : q11EdgeS004G014082P02U = N3.frac (9139517910401486274541) (5603632866192731045000) := rfl
  have hInt2 : (5603632866192731045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5603632866192731045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (31400701299075361992158195195706792025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (9139517910401486274541 : Int) * (9139517910401486274541 : Int) * (31400701299075361992158195195706792025000000 : Int) = (83530787634549550093734484287264811224760681 : Int) * 5603632866192731045000 * 5603632866192731045000 := rfl
  have hBridge6 : (q11EdgeS004G014082P02U * q11EdgeS004G014082P02U) = N3.frac (83530787634549550093734484287264811224760681) (31400701299075361992158195195706792025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G014082P02U ^ 2) = (q11EdgeS004G014082P02U * q11EdgeS004G014082P02U) := pow_two q11EdgeS004G014082P02U
  have hBridge8 : (q11EdgeS004G014082P02U ^ 2) = N3.frac (83530787634549550093734484287264811224760681) (31400701299075361992158195195706792025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G014082Y = N3.frac (795677210130000000) (1120726573238546209) := rfl
  have hInt10 : (1120726573238546209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1120726573238546209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1256028051963014479686327807828271681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (795677210130000000 : Int) * (795677210130000000 : Int) * (1256028051963014479686327807828271681 : Int) = (633102222720260174616900000000000000 : Int) * 1120726573238546209 * 1120726573238546209 := rfl
  have hBridge14 : (q11EdgeS004G014082Y * q11EdgeS004G014082Y) = N3.frac (633102222720260174616900000000000000) (1256028051963014479686327807828271681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G014082Y ^ 2) = (q11EdgeS004G014082Y * q11EdgeS004G014082Y) := pow_two q11EdgeS004G014082Y
  have hBridge16 : (q11EdgeS004G014082Y ^ 2) = N3.frac (633102222720260174616900000000000000) (1256028051963014479686327807828271681) := hBridge15.trans hBridge14
  have hInt17 : (31400701299075361992158195195706792025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1256028051963014479686327807828271681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (31400701299075361992158195195706792025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((83530787634549550093734484287264811224760681 : Int) * 1256028051963014479686327807828271681 + (633102222720260174616900000000000000 : Int) * 31400701299075361992158195195706792025000000) * (31400701299075361992158195195706792025000000 : Int) = (99358343202556054459156984287264811224760681 : Int) * 31400701299075361992158195195706792025000000 * 1256028051963014479686327807828271681 := rfl
  have hBridge21 : ((q11EdgeS004G014082P02U ^ 2) + (q11EdgeS004G014082Y ^ 2)) = N3.frac (99358343202556054459156984287264811224760681) (31400701299075361992158195195706792025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G014082P02LogArgument = N3.frac (99358343202556054459156984287264811224760681) (31400701299075361992158195195706792025000000) := rfl
  have hInt23 : (31400701299075361992158195195706792025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (31400701299075361992158195195706792025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (99358343202556054459156984287264811224760681 : Int) * 31400701299075361992158195195706792025000000 = (99358343202556054459156984287264811224760681 : Int) * 31400701299075361992158195195706792025000000 := rfl
  have hBridge26 : ((q11EdgeS004G014082P02U ^ 2) + (q11EdgeS004G014082Y ^ 2)) = q11EdgeS004G014082P02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G014082P02AtanArgument_exact : q11EdgeS004G014082P02U / q11EdgeS004G014082Y = q11EdgeS004G014082P02AtanArgument := by
  have hBridge1 : q11EdgeS004G014082P02U = N3.frac (9139517910401486274541) (5603632866192731045000) := rfl
  have hBridge2 : q11EdgeS004G014082Y = N3.frac (795677210130000000) (1120726573238546209) := rfl
  have hInt3 : (5603632866192731045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1120726573238546209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3978386050650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (795677210130000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (9139517910401486274541 : Int) * 1120726573238546209 * (3978386050650000000000 : Int) = (9139517910401486274541 : Int) * 5603632866192731045000 * (795677210130000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G014082P02U / q11EdgeS004G014082Y) = N3.frac (9139517910401486274541) (3978386050650000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G014082P02AtanArgument = N3.frac (9139517910401486274541) (3978386050650000000000) := rfl
  have hInt10 : (3978386050650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (3978386050650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (9139517910401486274541 : Int) * 3978386050650000000000 = (9139517910401486274541 : Int) * 3978386050650000000000 := rfl
  have hBridge13 : (q11EdgeS004G014082P02U / q11EdgeS004G014082Y) = q11EdgeS004G014082P02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G014082P02LogK : Int := 2
def q11EdgeS004G014082P02LogDown : Rat := ((869770810429 : Rat) / 1099511627776)
def q11EdgeS004G014082P02LogUp : Rat := ((434885405215 : Rat) / 549755813888)
def q11EdgeS004G014082P02LogY : Rat := ((-229740817347 : Rat) / 1969282438205)
theorem q11EdgeS004G014082P02LogK_exact : logRed q11EdgeS004G014082P02LogArgument = q11EdgeS004G014082P02LogK := by
  have hBridge1 : q11EdgeS004G014082P02LogArgument = N3.frac (99358343202556054459156984287264811224760681) (31400701299075361992158195195706792025000000) := rfl
  have hInt2 : (31400701299075361992158195195706792025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (7308427641794339900287385006378376528829721 : Int) * 99358343202556054459156984287264811224760681 + (-23125383569883263571825920611005634069337089 : Int) * 31400701299075361992158195195706792025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G014082P02LogArgument.num = (99358343202556054459156984287264811224760681 : Int) ∧ q11EdgeS004G014082P02LogArgument.den = (31400701299075361992158195195706792025000000 : Nat) := N3.canonical hInt2 (7308427641794339900287385006378376528829721) (-23125383569883263571825920611005634069337089) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 146 ≤ 99358343202556054459156984287264811224760681 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (99358343202556054459156984287264811224760681 : Nat) < 2 ^ (146 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 99358343202556054459156984287264811224760681 = 146 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 31400701299075361992158195195706792025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (31400701299075361992158195195706792025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 31400701299075361992158195195706792025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (31400701299075361992158195195706792025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (125602805196301447968632780782827168100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (99358343202556054459156984287264811224760681 : Int) * 1 * (125602805196301447968632780782827168100000000 : Int) = (99358343202556054459156984287264811224760681 : Int) * 31400701299075361992158195195706792025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS004G014082P02LogArgument / pow2z (2 : Int)) = N3.frac (99358343202556054459156984287264811224760681) (125602805196301447968632780782827168100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (125602805196301447968632780782827168100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 125602805196301447968632780782827168099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (99358343202556054459156984287264811224760681 : Int) * 3 ≤ (4 : Int) * 125602805196301447968632780782827168100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 204336191177537628497060170269514238725717957 rfl
  have hBridge42 : (q11EdgeS004G014082P02LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (125602805196301447968632780782827168100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 125602805196301447968632780782827168099999999 rfl
  have hInt45 : (2 : Int) * 125602805196301447968632780782827168100000000 ≤ (99358343202556054459156984287264811224760681 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 46869419215065267440205391296140097474282043 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G014082P02LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (146 : Int) - 144 = 2 := rfl
  have he : (Nat.log2 q11EdgeS004G014082P02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G014082P02LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 99358343202556054459156984287264811224760681 : Int) - (Nat.log2 31400701299075361992158195195706792025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G014082P02LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS004G014082P02LogDown_exact : rdn (q11EdgeS004G014082P02LogArgument / pow2z q11EdgeS004G014082P02LogK) = q11EdgeS004G014082P02LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G014082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G014082P02LogK]
  have hBridge8 : pow2z q11EdgeS004G014082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G014082P02LogArgument = N3.frac (99358343202556054459156984287264811224760681) (31400701299075361992158195195706792025000000) := rfl
  have hInt10 : (31400701299075361992158195195706792025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (125602805196301447968632780782827168100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (99358343202556054459156984287264811224760681 : Int) * 1 * (125602805196301447968632780782827168100000000 : Int) = (99358343202556054459156984287264811224760681 : Int) * 31400701299075361992158195195706792025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G014082P02LogArgument / pow2z q11EdgeS004G014082P02LogK) = N3.frac (99358343202556054459156984287264811224760681) (125602805196301447968632780782827168100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (125602805196301447968632780782827168100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (869770810429 : Int) * 125602805196301447968632780782827168100000000 ≤ (99358343202556054459156984287264811224760681 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 25949489207889589834304732325956447452275456 rfl
  have hInt18 : (99358343202556054459156984287264811224760681 : Int) * 1099511627776 < ((869770810429 : Int)+1) * 125602805196301447968632780782827168100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 99653315988411858134328048456870720647724543 rfl
  have hBridge19 : (rdn (q11EdgeS004G014082P02LogArgument / pow2z q11EdgeS004G014082P02LogK)) = N3.frac (869770810429) 1099511627776 := root129_rdn_cert (869770810429 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G014082P02LogDown = N3.frac (869770810429) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (869770810429 : Int) * 1099511627776 = (869770810429 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G014082P02LogArgument / pow2z q11EdgeS004G014082P02LogK)) = q11EdgeS004G014082P02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G014082P02LogUp_exact : rup (q11EdgeS004G014082P02LogArgument / pow2z q11EdgeS004G014082P02LogK) = q11EdgeS004G014082P02LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G014082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G014082P02LogK]
  have hBridge8 : pow2z q11EdgeS004G014082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G014082P02LogArgument = N3.frac (99358343202556054459156984287264811224760681) (31400701299075361992158195195706792025000000) := rfl
  have hInt10 : (31400701299075361992158195195706792025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (125602805196301447968632780782827168100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (99358343202556054459156984287264811224760681 : Int) * 1 * (125602805196301447968632780782827168100000000 : Int) = (99358343202556054459156984287264811224760681 : Int) * 31400701299075361992158195195706792025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G014082P02LogArgument / pow2z q11EdgeS004G014082P02LogK) = N3.frac (99358343202556054459156984287264811224760681) (125602805196301447968632780782827168100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (125602805196301447968632780782827168100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((869770810430 : Int)-1) * 125602805196301447968632780782827168100000000 < (99358343202556054459156984287264811224760681 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25949489207889589834304732325956447452275455 rfl
  have hInt18 : (99358343202556054459156984287264811224760681 : Int) * 1099511627776 ≤ (869770810430 : Int) * 125602805196301447968632780782827168100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 99653315988411858134328048456870720647724544 rfl
  have hBridge19 : (rup (q11EdgeS004G014082P02LogArgument / pow2z q11EdgeS004G014082P02LogK)) = N3.frac (869770810430) 1099511627776 := root129_rup_cert (869770810430 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G014082P02LogUp = N3.frac (434885405215) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (869770810430 : Int) * 549755813888 = (434885405215 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G014082P02LogArgument / pow2z q11EdgeS004G014082P02LogK)) = q11EdgeS004G014082P02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G014082P02LogY_exact : logCoordinate q11EdgeS004G014082P02LogDown = q11EdgeS004G014082P02LogY := by
  have hBridge1 : q11EdgeS004G014082P02LogDown = N3.frac (869770810429) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((869770810429 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-229740817347 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G014082P02LogDown - (1 : Rat)) = N3.frac (-229740817347) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((869770810429 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1969282438205 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G014082P02LogDown + (1 : Rat)) = N3.frac (1969282438205) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1969282438205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1969282438205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-229740817347 : Int) * 1099511627776 * (1969282438205 : Int) = (-229740817347 : Int) * 1099511627776 * (1969282438205 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G014082P02LogDown - (1 : Rat)) / (q11EdgeS004G014082P02LogDown + (1 : Rat))) = N3.frac (-229740817347) (1969282438205) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G014082P02LogDown = ((q11EdgeS004G014082P02LogDown - (1 : Rat)) / (q11EdgeS004G014082P02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G014082P02LogDown = N3.frac (-229740817347) (1969282438205) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G014082P02LogY = N3.frac (-229740817347) (1969282438205) := rfl
  have hInt23 : (1969282438205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1969282438205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-229740817347 : Int) * 1969282438205 = (-229740817347 : Int) * 1969282438205 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G014082P02LogDown = q11EdgeS004G014082P02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G014082P02LogH0 : Rat := ((67850457701050404351841330825217853145987346409215915049709956237649715227880112703673701001898293808507107338985100659196668 : Rat) / 67541516034817963094045853602850468115811910782064391501601107571767909048225467974027677824258592376734160565170965595703125)
def q11EdgeS004G014082P02LogH1 : Rat := ((17559874819938815125723841870281206549598465088492501463943681399690121734630090648540097996929965581 : Rat) / 52248766671106477422951615398740109717018271547606872755522324540106531889887201863306937857715234375)
def q11EdgeS004G014082P02LogH2 : Rat := ((907016348594709212497570327377923987338260371246955311420655916784894799328 : Rat) / 4490955717837363049631032214514086988347693070072866889675635234649027453125)
def q11EdgeS004G014082P02LogH3 : Rat := ((167204699653530116075745438293728512967602311121767 : Rat) / 1158037856847405882992277613722675998970602012748125)
def q11EdgeS004G014082P02LogH4 : Rat := ((43133834124046334624907956 : Rat) / 383929258820840334718580475)
def q11EdgeS004G014082P02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G014082P02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G014082P02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G014082P02LogP1 : Rat := ((52780843155267616118409 : Rat) / 3878073321422629643622025)
def q11EdgeS004G014082P02LogP2 : Rat := ((2785817404180960362768062292667622299908691281 : Rat) / 15039452686329946532367241736658129856761065100625)
def q11EdgeS004G014082P02LogP3 : Rat := ((147037791469290039784836142412665352511779031745669884790744321891929 : Rat) / 58324100231654065579623794993689441407112897013933336229553704346091265625)
def q11EdgeS004G014082P02LogP4 : Rat := ((7760778609437544272099589753432356286397565002505052022474088611345922630030669882165420961 : Rat) / 226185137104357045121002664063809998774970872500462652621308764242885419436741133607389341375390625)
def q11EdgeS004G014082P02LogP5 : Rat := ((409620438547478936441346361528570703580923014945248779165080072430688026411362188701573055957577543328224306571049 : Rat) / 877162545906726793429166929907148936568985854312524564955858539893089727899032051610749062652708991905638448898324228515625)
def q11EdgeS004G014082P02LogP6 : Rat := ((21620112120166422796761984795892537090002905801600937459448424129917189091576182495076682191105484225064930864501298536798624765955341041 : Rat) / 3401700667832029826208678462751526597138547255421268765261922239554178364014571259221475210713432093100736638072934210249430012312414141914306640625)
theorem q11EdgeS004G014082P02LogH6_exact : hsum (q11EdgeS004G014082P02LogY ^ 2) 6 0 = q11EdgeS004G014082P02LogH6 := by
  have hBridge1 : q11EdgeS004G014082P02LogY = N3.frac (-229740817347) (1969282438205) := rfl
  have hInt2 : (1969282438205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1969282438205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3878073321422629643622025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-229740817347 : Int) * (-229740817347 : Int) * (3878073321422629643622025 : Int) = (52780843155267616118409 : Int) * 1969282438205 * 1969282438205 := rfl
  have hBridge6 : (q11EdgeS004G014082P02LogY * q11EdgeS004G014082P02LogY) = N3.frac (52780843155267616118409) (3878073321422629643622025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G014082P02LogY ^ 2) = (q11EdgeS004G014082P02LogY * q11EdgeS004G014082P02LogY) := pow_two q11EdgeS004G014082P02LogY
  have hBridge8 : (q11EdgeS004G014082P02LogY ^ 2) = N3.frac (52780843155267616118409) (3878073321422629643622025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G014082P02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G014082P02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G014082P02LogH5_exact : hsum (q11EdgeS004G014082P02LogY ^ 2) 5 1 = q11EdgeS004G014082P02LogH5 := by
  have hBridge1 : q11EdgeS004G014082P02LogY = N3.frac (-229740817347) (1969282438205) := rfl
  have hInt2 : (1969282438205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1969282438205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3878073321422629643622025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-229740817347 : Int) * (-229740817347 : Int) * (3878073321422629643622025 : Int) = (52780843155267616118409 : Int) * 1969282438205 * 1969282438205 := rfl
  have hBridge6 : (q11EdgeS004G014082P02LogY * q11EdgeS004G014082P02LogY) = N3.frac (52780843155267616118409) (3878073321422629643622025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G014082P02LogY ^ 2) = (q11EdgeS004G014082P02LogY * q11EdgeS004G014082P02LogY) := pow_two q11EdgeS004G014082P02LogY
  have hBridge8 : (q11EdgeS004G014082P02LogY ^ 2) = N3.frac (52780843155267616118409) (3878073321422629643622025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G014082P02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G014082P02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3878073321422629643622025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (52780843155267616118409 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3878073321422629643622025 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G014082P02LogY ^ 2) * q11EdgeS004G014082P02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G014082P02LogY ^ 2) * q11EdgeS004G014082P02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G014082P02LogY ^ 2) * q11EdgeS004G014082P02LogH6)) = q11EdgeS004G014082P02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G014082P02LogY ^ 2) 5 0 q11EdgeS004G014082P02LogH6 q11EdgeS004G014082P02LogH5 q11EdgeS004G014082P02LogH6_exact hBridge32
theorem q11EdgeS004G014082P02LogH4_exact : hsum (q11EdgeS004G014082P02LogY ^ 2) 4 2 = q11EdgeS004G014082P02LogH4 := by
  have hBridge1 : q11EdgeS004G014082P02LogY = N3.frac (-229740817347) (1969282438205) := rfl
  have hInt2 : (1969282438205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1969282438205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3878073321422629643622025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-229740817347 : Int) * (-229740817347 : Int) * (3878073321422629643622025 : Int) = (52780843155267616118409 : Int) * 1969282438205 * 1969282438205 := rfl
  have hBridge6 : (q11EdgeS004G014082P02LogY * q11EdgeS004G014082P02LogY) = N3.frac (52780843155267616118409) (3878073321422629643622025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G014082P02LogY ^ 2) = (q11EdgeS004G014082P02LogY * q11EdgeS004G014082P02LogY) := pow_two q11EdgeS004G014082P02LogY
  have hBridge8 : (q11EdgeS004G014082P02LogY ^ 2) = N3.frac (52780843155267616118409) (3878073321422629643622025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G014082P02LogH4 = N3.frac (43133834124046334624907956) (383929258820840334718580475) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G014082P02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3878073321422629643622025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (42658806535648926079842275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (52780843155267616118409 : Int) * (1 : Int) * (42658806535648926079842275 : Int) = (52780843155267616118409 : Int) * 3878073321422629643622025 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G014082P02LogY ^ 2) * q11EdgeS004G014082P02LogH5) = N3.frac (52780843155267616118409) (42658806535648926079842275) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (42658806535648926079842275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (383929258820840334718580475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 42658806535648926079842275 + (52780843155267616118409 : Int) * 9) * (383929258820840334718580475 : Int) = (43133834124046334624907956 : Int) * 9 * 42658806535648926079842275 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G014082P02LogY ^ 2) * q11EdgeS004G014082P02LogH5)) = N3.frac (43133834124046334624907956) (383929258820840334718580475) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (383929258820840334718580475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (383929258820840334718580475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (43133834124046334624907956 : Int) * 383929258820840334718580475 = (43133834124046334624907956 : Int) * 383929258820840334718580475 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G014082P02LogY ^ 2) * q11EdgeS004G014082P02LogH5)) = q11EdgeS004G014082P02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G014082P02LogY ^ 2) 4 1 q11EdgeS004G014082P02LogH5 q11EdgeS004G014082P02LogH4 q11EdgeS004G014082P02LogH5_exact hBridge32
theorem q11EdgeS004G014082P02LogH3_exact : hsum (q11EdgeS004G014082P02LogY ^ 2) 3 3 = q11EdgeS004G014082P02LogH3 := by
  have hBridge1 : q11EdgeS004G014082P02LogY = N3.frac (-229740817347) (1969282438205) := rfl
  have hInt2 : (1969282438205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1969282438205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3878073321422629643622025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-229740817347 : Int) * (-229740817347 : Int) * (3878073321422629643622025 : Int) = (52780843155267616118409 : Int) * 1969282438205 * 1969282438205 := rfl
  have hBridge6 : (q11EdgeS004G014082P02LogY * q11EdgeS004G014082P02LogY) = N3.frac (52780843155267616118409) (3878073321422629643622025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G014082P02LogY ^ 2) = (q11EdgeS004G014082P02LogY * q11EdgeS004G014082P02LogY) := pow_two q11EdgeS004G014082P02LogY
  have hBridge8 : (q11EdgeS004G014082P02LogY ^ 2) = N3.frac (52780843155267616118409) (3878073321422629643622025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G014082P02LogH3 = N3.frac (167204699653530116075745438293728512967602311121767) (1158037856847405882992277613722675998970602012748125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G014082P02LogH4 = N3.frac (43133834124046334624907956) (383929258820840334718580475) := rfl
  have hInt19 : (3878073321422629643622025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (383929258820840334718580475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (165433979549629411856039659103239428424371716106875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (52780843155267616118409 : Int) * (43133834124046334624907956 : Int) * (165433979549629411856039659103239428424371716106875 : Int) = (252960014842957745672254170069869220461513573556 : Int) * 3878073321422629643622025 * 383929258820840334718580475 := rfl
  have hBridge23 : ((q11EdgeS004G014082P02LogY ^ 2) * q11EdgeS004G014082P02LogH4) = N3.frac (252960014842957745672254170069869220461513573556) (165433979549629411856039659103239428424371716106875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (165433979549629411856039659103239428424371716106875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1158037856847405882992277613722675998970602012748125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 165433979549629411856039659103239428424371716106875 + (252960014842957745672254170069869220461513573556 : Int) * 7) * (1158037856847405882992277613722675998970602012748125 : Int) = (167204699653530116075745438293728512967602311121767 : Int) * 7 * 165433979549629411856039659103239428424371716106875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G014082P02LogY ^ 2) * q11EdgeS004G014082P02LogH4)) = N3.frac (167204699653530116075745438293728512967602311121767) (1158037856847405882992277613722675998970602012748125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1158037856847405882992277613722675998970602012748125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1158037856847405882992277613722675998970602012748125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (167204699653530116075745438293728512967602311121767 : Int) * 1158037856847405882992277613722675998970602012748125 = (167204699653530116075745438293728512967602311121767 : Int) * 1158037856847405882992277613722675998970602012748125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G014082P02LogY ^ 2) * q11EdgeS004G014082P02LogH4)) = q11EdgeS004G014082P02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G014082P02LogY ^ 2) 3 2 q11EdgeS004G014082P02LogH4 q11EdgeS004G014082P02LogH3 q11EdgeS004G014082P02LogH4_exact hBridge32
theorem q11EdgeS004G014082P02LogH2_exact : hsum (q11EdgeS004G014082P02LogY ^ 2) 2 4 = q11EdgeS004G014082P02LogH2 := by
  have hBridge1 : q11EdgeS004G014082P02LogY = N3.frac (-229740817347) (1969282438205) := rfl
  have hInt2 : (1969282438205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1969282438205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3878073321422629643622025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-229740817347 : Int) * (-229740817347 : Int) * (3878073321422629643622025 : Int) = (52780843155267616118409 : Int) * 1969282438205 * 1969282438205 := rfl
  have hBridge6 : (q11EdgeS004G014082P02LogY * q11EdgeS004G014082P02LogY) = N3.frac (52780843155267616118409) (3878073321422629643622025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G014082P02LogY ^ 2) = (q11EdgeS004G014082P02LogY * q11EdgeS004G014082P02LogY) := pow_two q11EdgeS004G014082P02LogY
  have hBridge8 : (q11EdgeS004G014082P02LogY ^ 2) = N3.frac (52780843155267616118409) (3878073321422629643622025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G014082P02LogH2 = N3.frac (907016348594709212497570327377923987338260371246955311420655916784894799328) (4490955717837363049631032214514086988347693070072866889675635234649027453125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G014082P02LogH3 = N3.frac (167204699653530116075745438293728512967602311121767) (1158037856847405882992277613722675998970602012748125) := rfl
  have hInt19 : (3878073321422629643622025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1158037856847405882992277613722675998970602012748125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4490955717837363049631032214514086988347693070072866889675635234649027453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (52780843155267616118409 : Int) * (167204699653530116075745438293728512967602311121767 : Int) * (4490955717837363049631032214514086988347693070072866889675635234649027453125 : Int) = (8825205027236602571363884475106589668721757232381933485528869855089308703 : Int) * 3878073321422629643622025 * 1158037856847405882992277613722675998970602012748125 := rfl
  have hBridge23 : ((q11EdgeS004G014082P02LogY ^ 2) * q11EdgeS004G014082P02LogH3) = N3.frac (8825205027236602571363884475106589668721757232381933485528869855089308703) (4490955717837363049631032214514086988347693070072866889675635234649027453125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4490955717837363049631032214514086988347693070072866889675635234649027453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4490955717837363049631032214514086988347693070072866889675635234649027453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4490955717837363049631032214514086988347693070072866889675635234649027453125 + (8825205027236602571363884475106589668721757232381933485528869855089308703 : Int) * 5) * (4490955717837363049631032214514086988347693070072866889675635234649027453125 : Int) = (907016348594709212497570327377923987338260371246955311420655916784894799328 : Int) * 5 * 4490955717837363049631032214514086988347693070072866889675635234649027453125 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G014082P02LogY ^ 2) * q11EdgeS004G014082P02LogH3)) = N3.frac (907016348594709212497570327377923987338260371246955311420655916784894799328) (4490955717837363049631032214514086988347693070072866889675635234649027453125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4490955717837363049631032214514086988347693070072866889675635234649027453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4490955717837363049631032214514086988347693070072866889675635234649027453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (907016348594709212497570327377923987338260371246955311420655916784894799328 : Int) * 4490955717837363049631032214514086988347693070072866889675635234649027453125 = (907016348594709212497570327377923987338260371246955311420655916784894799328 : Int) * 4490955717837363049631032214514086988347693070072866889675635234649027453125 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G014082P02LogY ^ 2) * q11EdgeS004G014082P02LogH3)) = q11EdgeS004G014082P02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G014082P02LogY ^ 2) 2 3 q11EdgeS004G014082P02LogH3 q11EdgeS004G014082P02LogH2 q11EdgeS004G014082P02LogH3_exact hBridge32
theorem q11EdgeS004G014082P02LogH1_exact : hsum (q11EdgeS004G014082P02LogY ^ 2) 1 5 = q11EdgeS004G014082P02LogH1 := by
  have hBridge1 : q11EdgeS004G014082P02LogY = N3.frac (-229740817347) (1969282438205) := rfl
  have hInt2 : (1969282438205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1969282438205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3878073321422629643622025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-229740817347 : Int) * (-229740817347 : Int) * (3878073321422629643622025 : Int) = (52780843155267616118409 : Int) * 1969282438205 * 1969282438205 := rfl
  have hBridge6 : (q11EdgeS004G014082P02LogY * q11EdgeS004G014082P02LogY) = N3.frac (52780843155267616118409) (3878073321422629643622025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G014082P02LogY ^ 2) = (q11EdgeS004G014082P02LogY * q11EdgeS004G014082P02LogY) := pow_two q11EdgeS004G014082P02LogY
  have hBridge8 : (q11EdgeS004G014082P02LogY ^ 2) = N3.frac (52780843155267616118409) (3878073321422629643622025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G014082P02LogH1 = N3.frac (17559874819938815125723841870281206549598465088492501463943681399690121734630090648540097996929965581) (52248766671106477422951615398740109717018271547606872755522324540106531889887201863306937857715234375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G014082P02LogH2 = N3.frac (907016348594709212497570327377923987338260371246955311420655916784894799328) (4490955717837363049631032214514086988347693070072866889675635234649027453125) := rfl
  have hInt19 : (3878073321422629643622025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4490955717837363049631032214514086988347693070072866889675635234649027453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (17416255557035492474317205132913369905672757182535624251840774846702177296629067287768979285905078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (52780843155267616118409 : Int) * (907016348594709212497570327377923987338260371246955311420655916784894799328 : Int) * (17416255557035492474317205132913369905672757182535624251840774846702177296629067287768979285905078125 : Int) = (47873087634440883802212245789278881308569301985625737367635517662648146000341120257039570341629152 : Int) * 3878073321422629643622025 * 4490955717837363049631032214514086988347693070072866889675635234649027453125 := rfl
  have hBridge23 : ((q11EdgeS004G014082P02LogY ^ 2) * q11EdgeS004G014082P02LogH2) = N3.frac (47873087634440883802212245789278881308569301985625737367635517662648146000341120257039570341629152) (17416255557035492474317205132913369905672757182535624251840774846702177296629067287768979285905078125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (17416255557035492474317205132913369905672757182535624251840774846702177296629067287768979285905078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (52248766671106477422951615398740109717018271547606872755522324540106531889887201863306937857715234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 17416255557035492474317205132913369905672757182535624251840774846702177296629067287768979285905078125 + (47873087634440883802212245789278881308569301985625737367635517662648146000341120257039570341629152 : Int) * 3) * (52248766671106477422951615398740109717018271547606872755522324540106531889887201863306937857715234375 : Int) = (17559874819938815125723841870281206549598465088492501463943681399690121734630090648540097996929965581 : Int) * 3 * 17416255557035492474317205132913369905672757182535624251840774846702177296629067287768979285905078125 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G014082P02LogY ^ 2) * q11EdgeS004G014082P02LogH2)) = N3.frac (17559874819938815125723841870281206549598465088492501463943681399690121734630090648540097996929965581) (52248766671106477422951615398740109717018271547606872755522324540106531889887201863306937857715234375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (52248766671106477422951615398740109717018271547606872755522324540106531889887201863306937857715234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (52248766671106477422951615398740109717018271547606872755522324540106531889887201863306937857715234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (17559874819938815125723841870281206549598465088492501463943681399690121734630090648540097996929965581 : Int) * 52248766671106477422951615398740109717018271547606872755522324540106531889887201863306937857715234375 = (17559874819938815125723841870281206549598465088492501463943681399690121734630090648540097996929965581 : Int) * 52248766671106477422951615398740109717018271547606872755522324540106531889887201863306937857715234375 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G014082P02LogY ^ 2) * q11EdgeS004G014082P02LogH2)) = q11EdgeS004G014082P02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G014082P02LogY ^ 2) 1 4 q11EdgeS004G014082P02LogH2 q11EdgeS004G014082P02LogH1 q11EdgeS004G014082P02LogH2_exact hBridge32
theorem q11EdgeS004G014082P02LogH0_exact : hsum (q11EdgeS004G014082P02LogY ^ 2) 0 6 = q11EdgeS004G014082P02LogH0 := by
  have hBridge1 : q11EdgeS004G014082P02LogY = N3.frac (-229740817347) (1969282438205) := rfl
  have hInt2 : (1969282438205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1969282438205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3878073321422629643622025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-229740817347 : Int) * (-229740817347 : Int) * (3878073321422629643622025 : Int) = (52780843155267616118409 : Int) * 1969282438205 * 1969282438205 := rfl
  have hBridge6 : (q11EdgeS004G014082P02LogY * q11EdgeS004G014082P02LogY) = N3.frac (52780843155267616118409) (3878073321422629643622025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G014082P02LogY ^ 2) = (q11EdgeS004G014082P02LogY * q11EdgeS004G014082P02LogY) := pow_two q11EdgeS004G014082P02LogY
  have hBridge8 : (q11EdgeS004G014082P02LogY ^ 2) = N3.frac (52780843155267616118409) (3878073321422629643622025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G014082P02LogH0 = N3.frac (67850457701050404351841330825217853145987346409215915049709956237649715227880112703673701001898293808507107338985100659196668) (67541516034817963094045853602850468115811910782064391501601107571767909048225467974027677824258592376734160565170965595703125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G014082P02LogH1 = N3.frac (17559874819938815125723841870281206549598465088492501463943681399690121734630090648540097996929965581) (52248766671106477422951615398740109717018271547606872755522324540106531889887201863306937857715234375) := rfl
  have hInt19 : (3878073321422629643622025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (52248766671106477422951615398740109717018271547606872755522324540106531889887201863306937857715234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (67541516034817963094045853602850468115811910782064391501601107571767909048225467974027677824258592376734160565170965595703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (52780843155267616118409 : Int) * (17559874819938815125723841870281206549598465088492501463943681399690121734630090648540097996929965581 : Int) * (67541516034817963094045853602850468115811910782064391501601107571767909048225467974027677824258592376734160565170965595703125 : Int) = (308941666232441257795477222367385030175435627151523548108848665881806179654644729646023177639701431772946773814135063493543 : Int) * 3878073321422629643622025 * 52248766671106477422951615398740109717018271547606872755522324540106531889887201863306937857715234375 := rfl
  have hBridge23 : ((q11EdgeS004G014082P02LogY ^ 2) * q11EdgeS004G014082P02LogH1) = N3.frac (308941666232441257795477222367385030175435627151523548108848665881806179654644729646023177639701431772946773814135063493543) (67541516034817963094045853602850468115811910782064391501601107571767909048225467974027677824258592376734160565170965595703125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (67541516034817963094045853602850468115811910782064391501601107571767909048225467974027677824258592376734160565170965595703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (67541516034817963094045853602850468115811910782064391501601107571767909048225467974027677824258592376734160565170965595703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 67541516034817963094045853602850468115811910782064391501601107571767909048225467974027677824258592376734160565170965595703125 + (308941666232441257795477222367385030175435627151523548108848665881806179654644729646023177639701431772946773814135063493543 : Int) * 1) * (67541516034817963094045853602850468115811910782064391501601107571767909048225467974027677824258592376734160565170965595703125 : Int) = (67850457701050404351841330825217853145987346409215915049709956237649715227880112703673701001898293808507107338985100659196668 : Int) * 1 * 67541516034817963094045853602850468115811910782064391501601107571767909048225467974027677824258592376734160565170965595703125 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G014082P02LogY ^ 2) * q11EdgeS004G014082P02LogH1)) = N3.frac (67850457701050404351841330825217853145987346409215915049709956237649715227880112703673701001898293808507107338985100659196668) (67541516034817963094045853602850468115811910782064391501601107571767909048225467974027677824258592376734160565170965595703125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (67541516034817963094045853602850468115811910782064391501601107571767909048225467974027677824258592376734160565170965595703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (67541516034817963094045853602850468115811910782064391501601107571767909048225467974027677824258592376734160565170965595703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (67850457701050404351841330825217853145987346409215915049709956237649715227880112703673701001898293808507107338985100659196668 : Int) * 67541516034817963094045853602850468115811910782064391501601107571767909048225467974027677824258592376734160565170965595703125 = (67850457701050404351841330825217853145987346409215915049709956237649715227880112703673701001898293808507107338985100659196668 : Int) * 67541516034817963094045853602850468115811910782064391501601107571767909048225467974027677824258592376734160565170965595703125 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G014082P02LogY ^ 2) * q11EdgeS004G014082P02LogH1)) = q11EdgeS004G014082P02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G014082P02LogY ^ 2) 0 5 q11EdgeS004G014082P02LogH1 q11EdgeS004G014082P02LogH0 q11EdgeS004G014082P02LogH1_exact hBridge32
theorem q11EdgeS004G014082P02LogP0_exact : (q11EdgeS004G014082P02LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G014082P02LogP0 := by
  have hBridge1 : q11EdgeS004G014082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G014082P02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G014082P02LogP1_exact : (q11EdgeS004G014082P02LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G014082P02LogP1 := by
  have hBridge1 : q11EdgeS004G014082P02LogP1 = N3.frac (52780843155267616118409) (3878073321422629643622025) := rfl
  have hBridge2 : q11EdgeS004G014082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G014082P02LogY = N3.frac (-229740817347) (1969282438205) := rfl
  have hInt4 : (1969282438205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1969282438205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3878073321422629643622025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-229740817347 : Int) * (-229740817347 : Int) * (3878073321422629643622025 : Int) = (52780843155267616118409 : Int) * 1969282438205 * 1969282438205 := rfl
  have hBridge8 : (q11EdgeS004G014082P02LogY * q11EdgeS004G014082P02LogY) = N3.frac (52780843155267616118409) (3878073321422629643622025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G014082P02LogY ^ 2) = (q11EdgeS004G014082P02LogY * q11EdgeS004G014082P02LogY) := pow_two q11EdgeS004G014082P02LogY
  have hBridge10 : (q11EdgeS004G014082P02LogY ^ 2) = N3.frac (52780843155267616118409) (3878073321422629643622025) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3878073321422629643622025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3878073321422629643622025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (52780843155267616118409 : Int) * (3878073321422629643622025 : Int) = (52780843155267616118409 : Int) * 1 * 3878073321422629643622025 := rfl
  have hBridge15 : (q11EdgeS004G014082P02LogP0 * (q11EdgeS004G014082P02LogY ^ 2)) = N3.frac (52780843155267616118409) (3878073321422629643622025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3878073321422629643622025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3878073321422629643622025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (52780843155267616118409 : Int) * 3878073321422629643622025 = (52780843155267616118409 : Int) * 3878073321422629643622025 := rfl
  have hBridge19 : (q11EdgeS004G014082P02LogP0 * (q11EdgeS004G014082P02LogY ^ 2)) = q11EdgeS004G014082P02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G014082P02LogY ^ 2) 0 q11EdgeS004G014082P02LogP0 q11EdgeS004G014082P02LogP1 q11EdgeS004G014082P02LogP0_exact hBridge19
theorem q11EdgeS004G014082P02LogP2_exact : (q11EdgeS004G014082P02LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G014082P02LogP2 := by
  have hBridge1 : q11EdgeS004G014082P02LogP2 = N3.frac (2785817404180960362768062292667622299908691281) (15039452686329946532367241736658129856761065100625) := rfl
  have hBridge2 : q11EdgeS004G014082P02LogP1 = N3.frac (52780843155267616118409) (3878073321422629643622025) := rfl
  have hBridge3 : q11EdgeS004G014082P02LogY = N3.frac (-229740817347) (1969282438205) := rfl
  have hInt4 : (1969282438205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1969282438205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3878073321422629643622025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-229740817347 : Int) * (-229740817347 : Int) * (3878073321422629643622025 : Int) = (52780843155267616118409 : Int) * 1969282438205 * 1969282438205 := rfl
  have hBridge8 : (q11EdgeS004G014082P02LogY * q11EdgeS004G014082P02LogY) = N3.frac (52780843155267616118409) (3878073321422629643622025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G014082P02LogY ^ 2) = (q11EdgeS004G014082P02LogY * q11EdgeS004G014082P02LogY) := pow_two q11EdgeS004G014082P02LogY
  have hBridge10 : (q11EdgeS004G014082P02LogY ^ 2) = N3.frac (52780843155267616118409) (3878073321422629643622025) := hBridge9.trans hBridge8
  have hInt11 : (3878073321422629643622025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3878073321422629643622025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (15039452686329946532367241736658129856761065100625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (52780843155267616118409 : Int) * (52780843155267616118409 : Int) * (15039452686329946532367241736658129856761065100625 : Int) = (2785817404180960362768062292667622299908691281 : Int) * 3878073321422629643622025 * 3878073321422629643622025 := rfl
  have hBridge15 : (q11EdgeS004G014082P02LogP1 * (q11EdgeS004G014082P02LogY ^ 2)) = N3.frac (2785817404180960362768062292667622299908691281) (15039452686329946532367241736658129856761065100625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (15039452686329946532367241736658129856761065100625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (15039452686329946532367241736658129856761065100625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2785817404180960362768062292667622299908691281 : Int) * 15039452686329946532367241736658129856761065100625 = (2785817404180960362768062292667622299908691281 : Int) * 15039452686329946532367241736658129856761065100625 := rfl
  have hBridge19 : (q11EdgeS004G014082P02LogP1 * (q11EdgeS004G014082P02LogY ^ 2)) = q11EdgeS004G014082P02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G014082P02LogY ^ 2) 1 q11EdgeS004G014082P02LogP1 q11EdgeS004G014082P02LogP2 q11EdgeS004G014082P02LogP1_exact hBridge19
theorem q11EdgeS004G014082P02LogP3_exact : (q11EdgeS004G014082P02LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G014082P02LogP3 := by
  have hBridge1 : q11EdgeS004G014082P02LogP3 = N3.frac (147037791469290039784836142412665352511779031745669884790744321891929) (58324100231654065579623794993689441407112897013933336229553704346091265625) := rfl
  have hBridge2 : q11EdgeS004G014082P02LogP2 = N3.frac (2785817404180960362768062292667622299908691281) (15039452686329946532367241736658129856761065100625) := rfl
  have hBridge3 : q11EdgeS004G014082P02LogY = N3.frac (-229740817347) (1969282438205) := rfl
  have hInt4 : (1969282438205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1969282438205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3878073321422629643622025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-229740817347 : Int) * (-229740817347 : Int) * (3878073321422629643622025 : Int) = (52780843155267616118409 : Int) * 1969282438205 * 1969282438205 := rfl
  have hBridge8 : (q11EdgeS004G014082P02LogY * q11EdgeS004G014082P02LogY) = N3.frac (52780843155267616118409) (3878073321422629643622025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G014082P02LogY ^ 2) = (q11EdgeS004G014082P02LogY * q11EdgeS004G014082P02LogY) := pow_two q11EdgeS004G014082P02LogY
  have hBridge10 : (q11EdgeS004G014082P02LogY ^ 2) = N3.frac (52780843155267616118409) (3878073321422629643622025) := hBridge9.trans hBridge8
  have hInt11 : (15039452686329946532367241736658129856761065100625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3878073321422629643622025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (58324100231654065579623794993689441407112897013933336229553704346091265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2785817404180960362768062292667622299908691281 : Int) * (52780843155267616118409 : Int) * (58324100231654065579623794993689441407112897013933336229553704346091265625 : Int) = (147037791469290039784836142412665352511779031745669884790744321891929 : Int) * 15039452686329946532367241736658129856761065100625 * 3878073321422629643622025 := rfl
  have hBridge15 : (q11EdgeS004G014082P02LogP2 * (q11EdgeS004G014082P02LogY ^ 2)) = N3.frac (147037791469290039784836142412665352511779031745669884790744321891929) (58324100231654065579623794993689441407112897013933336229553704346091265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (58324100231654065579623794993689441407112897013933336229553704346091265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (58324100231654065579623794993689441407112897013933336229553704346091265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (147037791469290039784836142412665352511779031745669884790744321891929 : Int) * 58324100231654065579623794993689441407112897013933336229553704346091265625 = (147037791469290039784836142412665352511779031745669884790744321891929 : Int) * 58324100231654065579623794993689441407112897013933336229553704346091265625 := rfl
  have hBridge19 : (q11EdgeS004G014082P02LogP2 * (q11EdgeS004G014082P02LogY ^ 2)) = q11EdgeS004G014082P02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G014082P02LogY ^ 2) 2 q11EdgeS004G014082P02LogP2 q11EdgeS004G014082P02LogP3 q11EdgeS004G014082P02LogP2_exact hBridge19
theorem q11EdgeS004G014082P02LogP4_exact : (q11EdgeS004G014082P02LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G014082P02LogP4 := by
  have hBridge1 : q11EdgeS004G014082P02LogP4 = N3.frac (7760778609437544272099589753432356286397565002505052022474088611345922630030669882165420961) (226185137104357045121002664063809998774970872500462652621308764242885419436741133607389341375390625) := rfl
  have hBridge2 : q11EdgeS004G014082P02LogP3 = N3.frac (147037791469290039784836142412665352511779031745669884790744321891929) (58324100231654065579623794993689441407112897013933336229553704346091265625) := rfl
  have hBridge3 : q11EdgeS004G014082P02LogY = N3.frac (-229740817347) (1969282438205) := rfl
  have hInt4 : (1969282438205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1969282438205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3878073321422629643622025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-229740817347 : Int) * (-229740817347 : Int) * (3878073321422629643622025 : Int) = (52780843155267616118409 : Int) * 1969282438205 * 1969282438205 := rfl
  have hBridge8 : (q11EdgeS004G014082P02LogY * q11EdgeS004G014082P02LogY) = N3.frac (52780843155267616118409) (3878073321422629643622025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G014082P02LogY ^ 2) = (q11EdgeS004G014082P02LogY * q11EdgeS004G014082P02LogY) := pow_two q11EdgeS004G014082P02LogY
  have hBridge10 : (q11EdgeS004G014082P02LogY ^ 2) = N3.frac (52780843155267616118409) (3878073321422629643622025) := hBridge9.trans hBridge8
  have hInt11 : (58324100231654065579623794993689441407112897013933336229553704346091265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3878073321422629643622025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (226185137104357045121002664063809998774970872500462652621308764242885419436741133607389341375390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (147037791469290039784836142412665352511779031745669884790744321891929 : Int) * (52780843155267616118409 : Int) * (226185137104357045121002664063809998774970872500462652621308764242885419436741133607389341375390625 : Int) = (7760778609437544272099589753432356286397565002505052022474088611345922630030669882165420961 : Int) * 58324100231654065579623794993689441407112897013933336229553704346091265625 * 3878073321422629643622025 := rfl
  have hBridge15 : (q11EdgeS004G014082P02LogP3 * (q11EdgeS004G014082P02LogY ^ 2)) = N3.frac (7760778609437544272099589753432356286397565002505052022474088611345922630030669882165420961) (226185137104357045121002664063809998774970872500462652621308764242885419436741133607389341375390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (226185137104357045121002664063809998774970872500462652621308764242885419436741133607389341375390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (226185137104357045121002664063809998774970872500462652621308764242885419436741133607389341375390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7760778609437544272099589753432356286397565002505052022474088611345922630030669882165420961 : Int) * 226185137104357045121002664063809998774970872500462652621308764242885419436741133607389341375390625 = (7760778609437544272099589753432356286397565002505052022474088611345922630030669882165420961 : Int) * 226185137104357045121002664063809998774970872500462652621308764242885419436741133607389341375390625 := rfl
  have hBridge19 : (q11EdgeS004G014082P02LogP3 * (q11EdgeS004G014082P02LogY ^ 2)) = q11EdgeS004G014082P02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G014082P02LogY ^ 2) 3 q11EdgeS004G014082P02LogP3 q11EdgeS004G014082P02LogP4 q11EdgeS004G014082P02LogP3_exact hBridge19
theorem q11EdgeS004G014082P02LogP5_exact : (q11EdgeS004G014082P02LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G014082P02LogP5 := by
  have hBridge1 : q11EdgeS004G014082P02LogP5 = N3.frac (409620438547478936441346361528570703580923014945248779165080072430688026411362188701573055957577543328224306571049) (877162545906726793429166929907148936568985854312524564955858539893089727899032051610749062652708991905638448898324228515625) := rfl
  have hBridge2 : q11EdgeS004G014082P02LogP4 = N3.frac (7760778609437544272099589753432356286397565002505052022474088611345922630030669882165420961) (226185137104357045121002664063809998774970872500462652621308764242885419436741133607389341375390625) := rfl
  have hBridge3 : q11EdgeS004G014082P02LogY = N3.frac (-229740817347) (1969282438205) := rfl
  have hInt4 : (1969282438205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1969282438205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3878073321422629643622025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-229740817347 : Int) * (-229740817347 : Int) * (3878073321422629643622025 : Int) = (52780843155267616118409 : Int) * 1969282438205 * 1969282438205 := rfl
  have hBridge8 : (q11EdgeS004G014082P02LogY * q11EdgeS004G014082P02LogY) = N3.frac (52780843155267616118409) (3878073321422629643622025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G014082P02LogY ^ 2) = (q11EdgeS004G014082P02LogY * q11EdgeS004G014082P02LogY) := pow_two q11EdgeS004G014082P02LogY
  have hBridge10 : (q11EdgeS004G014082P02LogY ^ 2) = N3.frac (52780843155267616118409) (3878073321422629643622025) := hBridge9.trans hBridge8
  have hInt11 : (226185137104357045121002664063809998774970872500462652621308764242885419436741133607389341375390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3878073321422629643622025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (877162545906726793429166929907148936568985854312524564955858539893089727899032051610749062652708991905638448898324228515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7760778609437544272099589753432356286397565002505052022474088611345922630030669882165420961 : Int) * (52780843155267616118409 : Int) * (877162545906726793429166929907148936568985854312524564955858539893089727899032051610749062652708991905638448898324228515625 : Int) = (409620438547478936441346361528570703580923014945248779165080072430688026411362188701573055957577543328224306571049 : Int) * 226185137104357045121002664063809998774970872500462652621308764242885419436741133607389341375390625 * 3878073321422629643622025 := rfl
  have hBridge15 : (q11EdgeS004G014082P02LogP4 * (q11EdgeS004G014082P02LogY ^ 2)) = N3.frac (409620438547478936441346361528570703580923014945248779165080072430688026411362188701573055957577543328224306571049) (877162545906726793429166929907148936568985854312524564955858539893089727899032051610749062652708991905638448898324228515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (877162545906726793429166929907148936568985854312524564955858539893089727899032051610749062652708991905638448898324228515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (877162545906726793429166929907148936568985854312524564955858539893089727899032051610749062652708991905638448898324228515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (409620438547478936441346361528570703580923014945248779165080072430688026411362188701573055957577543328224306571049 : Int) * 877162545906726793429166929907148936568985854312524564955858539893089727899032051610749062652708991905638448898324228515625 = (409620438547478936441346361528570703580923014945248779165080072430688026411362188701573055957577543328224306571049 : Int) * 877162545906726793429166929907148936568985854312524564955858539893089727899032051610749062652708991905638448898324228515625 := rfl
  have hBridge19 : (q11EdgeS004G014082P02LogP4 * (q11EdgeS004G014082P02LogY ^ 2)) = q11EdgeS004G014082P02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G014082P02LogY ^ 2) 4 q11EdgeS004G014082P02LogP4 q11EdgeS004G014082P02LogP5 q11EdgeS004G014082P02LogP4_exact hBridge19
theorem q11EdgeS004G014082P02LogP6_exact : (q11EdgeS004G014082P02LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G014082P02LogP6 := by
  have hBridge1 : q11EdgeS004G014082P02LogP6 = N3.frac (21620112120166422796761984795892537090002905801600937459448424129917189091576182495076682191105484225064930864501298536798624765955341041) (3401700667832029826208678462751526597138547255421268765261922239554178364014571259221475210713432093100736638072934210249430012312414141914306640625) := rfl
  have hBridge2 : q11EdgeS004G014082P02LogP5 = N3.frac (409620438547478936441346361528570703580923014945248779165080072430688026411362188701573055957577543328224306571049) (877162545906726793429166929907148936568985854312524564955858539893089727899032051610749062652708991905638448898324228515625) := rfl
  have hBridge3 : q11EdgeS004G014082P02LogY = N3.frac (-229740817347) (1969282438205) := rfl
  have hInt4 : (1969282438205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1969282438205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3878073321422629643622025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-229740817347 : Int) * (-229740817347 : Int) * (3878073321422629643622025 : Int) = (52780843155267616118409 : Int) * 1969282438205 * 1969282438205 := rfl
  have hBridge8 : (q11EdgeS004G014082P02LogY * q11EdgeS004G014082P02LogY) = N3.frac (52780843155267616118409) (3878073321422629643622025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G014082P02LogY ^ 2) = (q11EdgeS004G014082P02LogY * q11EdgeS004G014082P02LogY) := pow_two q11EdgeS004G014082P02LogY
  have hBridge10 : (q11EdgeS004G014082P02LogY ^ 2) = N3.frac (52780843155267616118409) (3878073321422629643622025) := hBridge9.trans hBridge8
  have hInt11 : (877162545906726793429166929907148936568985854312524564955858539893089727899032051610749062652708991905638448898324228515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3878073321422629643622025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3401700667832029826208678462751526597138547255421268765261922239554178364014571259221475210713432093100736638072934210249430012312414141914306640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (409620438547478936441346361528570703580923014945248779165080072430688026411362188701573055957577543328224306571049 : Int) * (52780843155267616118409 : Int) * (3401700667832029826208678462751526597138547255421268765261922239554178364014571259221475210713432093100736638072934210249430012312414141914306640625 : Int) = (21620112120166422796761984795892537090002905801600937459448424129917189091576182495076682191105484225064930864501298536798624765955341041 : Int) * 877162545906726793429166929907148936568985854312524564955858539893089727899032051610749062652708991905638448898324228515625 * 3878073321422629643622025 := rfl
  have hBridge15 : (q11EdgeS004G014082P02LogP5 * (q11EdgeS004G014082P02LogY ^ 2)) = N3.frac (21620112120166422796761984795892537090002905801600937459448424129917189091576182495076682191105484225064930864501298536798624765955341041) (3401700667832029826208678462751526597138547255421268765261922239554178364014571259221475210713432093100736638072934210249430012312414141914306640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3401700667832029826208678462751526597138547255421268765261922239554178364014571259221475210713432093100736638072934210249430012312414141914306640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3401700667832029826208678462751526597138547255421268765261922239554178364014571259221475210713432093100736638072934210249430012312414141914306640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (21620112120166422796761984795892537090002905801600937459448424129917189091576182495076682191105484225064930864501298536798624765955341041 : Int) * 3401700667832029826208678462751526597138547255421268765261922239554178364014571259221475210713432093100736638072934210249430012312414141914306640625 = (21620112120166422796761984795892537090002905801600937459448424129917189091576182495076682191105484225064930864501298536798624765955341041 : Int) * 3401700667832029826208678462751526597138547255421268765261922239554178364014571259221475210713432093100736638072934210249430012312414141914306640625 := rfl
  have hBridge19 : (q11EdgeS004G014082P02LogP5 * (q11EdgeS004G014082P02LogY ^ 2)) = q11EdgeS004G014082P02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G014082P02LogY ^ 2) 5 q11EdgeS004G014082P02LogP5 q11EdgeS004G014082P02LogP6 q11EdgeS004G014082P02LogP5_exact hBridge19
def q11EdgeS004G014082P02LogPositive : QI := ⟨((633265215331 : Rat) / 549755813888), ((316632607667 : Rat) / 274877906944)⟩
theorem q11EdgeS004G014082P02LogPositive_exact : logPos q11EdgeS004G014082P02LogArgument q11EdgeS004G014082P02LogK = q11EdgeS004G014082P02LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G014082P02LogArgument q11EdgeS004G014082P02LogK q11EdgeS004G014082P02LogDown q11EdgeS004G014082P02LogUp q11EdgeS004G014082P02LogY q11EdgeS004G014082P02LogH0 q11EdgeS004G014082P02LogP6 q11EdgeS004G014082P02LogPositive
    q11EdgeS004G014082P02LogDown_exact q11EdgeS004G014082P02LogUp_exact q11EdgeS004G014082P02LogY_exact q11EdgeS004G014082P02LogH0_exact q11EdgeS004G014082P02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G014082P02LogDown = N3.frac (869770810429) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G014082P02LogUp = N3.frac (434885405215) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G014082P02LogY = N3.frac (-229740817347) (1969282438205) := rfl
  have hBridge7 : q11EdgeS004G014082P02LogH0 = N3.frac (67850457701050404351841330825217853145987346409215915049709956237649715227880112703673701001898293808507107338985100659196668) (67541516034817963094045853602850468115811910782064391501601107571767909048225467974027677824258592376734160565170965595703125) := rfl
  have hBridge8 : q11EdgeS004G014082P02LogP6 = N3.frac (21620112120166422796761984795892537090002905801600937459448424129917189091576182495076682191105484225064930864501298536798624765955341041) (3401700667832029826208678462751526597138547255421268765261922239554178364014571259221475210713432093100736638072934210249430012312414141914306640625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (869770810429 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 869770810428 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G014082P02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1969282438205 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1969282438204 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-229740817347 : Int) * 1 < (0 : Int) * 1969282438205 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 229740817346 rfl
  have hBridge16 : q11EdgeS004G014082P02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G014082P02LogY) = N3.frac (229740817347) (1969282438205) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-229740817347) (1969282438205))
  have hInt18 : (1969282438205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (67541516034817963094045853602850468115811910782064391501601107571767909048225467974027677824258592376734160565170965595703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (133008321377108422035174324301091853589131691978083693279582710280259594952864130500470366999910170292076273632893839930980420271337890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-229740817347 : Int) * (67850457701050404351841330825217853145987346409215915049709956237649715227880112703673701001898293808507107338985100659196668 : Int) * (133008321377108422035174324301091853589131691978083693279582710280259594952864130500470366999910170292076273632893839930980420271337890625 : Int) = (-15588019609607370476236873108241775581095748277372889856920883481321246550734969454668474077764606818131172341917099222898910998738999796 : Int) * 1969282438205 * 67541516034817963094045853602850468115811910782064391501601107571767909048225467974027677824258592376734160565170965595703125 := rfl
  have hBridge22 : (q11EdgeS004G014082P02LogY * q11EdgeS004G014082P02LogH0) = N3.frac (-15588019609607370476236873108241775581095748277372889856920883481321246550734969454668474077764606818131172341917099222898910998738999796) (133008321377108422035174324301091853589131691978083693279582710280259594952864130500470366999910170292076273632893839930980420271337890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (133008321377108422035174324301091853589131691978083693279582710280259594952864130500470366999910170292076273632893839930980420271337890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (133008321377108422035174324301091853589131691978083693279582710280259594952864130500470366999910170292076273632893839930980420271337890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-15588019609607370476236873108241775581095748277372889856920883481321246550734969454668474077764606818131172341917099222898910998738999796 : Int) * (133008321377108422035174324301091853589131691978083693279582710280259594952864130500470366999910170292076273632893839930980420271337890625 : Int) = (-31176039219214740952473746216483551162191496554745779713841766962642493101469938909336948155529213636262344683834198445797821997477999592 : Int) * 1 * 133008321377108422035174324301091853589131691978083693279582710280259594952864130500470366999910170292076273632893839930980420271337890625 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G014082P02LogY * q11EdgeS004G014082P02LogH0)) = N3.frac (-31176039219214740952473746216483551162191496554745779713841766962642493101469938909336948155529213636262344683834198445797821997477999592) (133008321377108422035174324301091853589131691978083693279582710280259594952864130500470366999910170292076273632893839930980420271337890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1969282438205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (3401700667832029826208678462751526597138547255421268765261922239554178364014571259221475210713432093100736638072934210249430012312414141914306640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6698909385191836507550508734258197570298905115347607058469608033354366460882072921507383793050713689845115205305842514178553635858094091578728667422022705078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (229740817347 : Int) * (21620112120166422796761984795892537090002905801600937459448424129917189091576182495076682191105484225064930864501298536798624765955341041 : Int) * (6698909385191836507550508734258197570298905115347607058469608033354366460882072921507383793050713689845115205305842514178553635858094091578728667422022705078125 : Int) = (4967022229620815054993272052026338439434780481464847593055110627398292337323464598936950770025532799360632120956575633386971210476136630059473838227 : Int) * 1969282438205 * 3401700667832029826208678462751526597138547255421268765261922239554178364014571259221475210713432093100736638072934210249430012312414141914306640625 := rfl
  have hBridge32 : ((-q11EdgeS004G014082P02LogY) * q11EdgeS004G014082P02LogP6) = N3.frac (4967022229620815054993272052026338439434780481464847593055110627398292337323464598936950770025532799360632120956575633386971210476136630059473838227) (6698909385191836507550508734258197570298905115347607058469608033354366460882072921507383793050713689845115205305842514178553635858094091578728667422022705078125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1969282438205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1969282438205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3878073321422629643622025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-229740817347 : Int) * (-229740817347 : Int) * (3878073321422629643622025 : Int) = (52780843155267616118409 : Int) * 1969282438205 * 1969282438205 := rfl
  have hBridge37 : (q11EdgeS004G014082P02LogY * q11EdgeS004G014082P02LogY) = N3.frac (52780843155267616118409) (3878073321422629643622025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G014082P02LogY ^ 2) = (q11EdgeS004G014082P02LogY * q11EdgeS004G014082P02LogY) := pow_two q11EdgeS004G014082P02LogY
  have hBridge39 : (q11EdgeS004G014082P02LogY ^ 2) = N3.frac (52780843155267616118409) (3878073321422629643622025) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3878073321422629643622025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3878073321422629643622025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3878073321422629643622025 - (52780843155267616118409 : Int) * 1) * (3878073321422629643622025 : Int) = (3825292478267362027503616 : Int) * 1 * 3878073321422629643622025 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G014082P02LogY ^ 2)) = N3.frac (3825292478267362027503616) (3878073321422629643622025) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (6698909385191836507550508734258197570298905115347607058469608033354366460882072921507383793050713689845115205305842514178553635858094091578728667422022705078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3878073321422629643622025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (6607736770270400294543351325460373797879797307417826519885599150805719595712885617828046881878385776813418296420909014797751641180408848778397954867200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3825292478267362027503616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (4967022229620815054993272052026338439434780481464847593055110627398292337323464598936950770025532799360632120956575633386971210476136630059473838227 : Int) * 3878073321422629643622025 * (6607736770270400294543351325460373797879797307417826519885599150805719595712885617828046881878385776813418296420909014797751641180408848778397954867200000000000 : Int) = (4967022229620815054993272052026338439434780481464847593055110627398292337323464598936950770025532799360632120956575633386971210476136630059473838227 : Int) * 6698909385191836507550508734258197570298905115347607058469608033354366460882072921507383793050713689845115205305842514178553635858094091578728667422022705078125 * (3825292478267362027503616 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G014082P02LogY) * q11EdgeS004G014082P02LogP6) / ((1 : Rat) - (q11EdgeS004G014082P02LogY ^ 2))) = N3.frac (4967022229620815054993272052026338439434780481464847593055110627398292337323464598936950770025532799360632120956575633386971210476136630059473838227) (6607736770270400294543351325460373797879797307417826519885599150805719595712885617828046881878385776813418296420909014797751641180408848778397954867200000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (6607736770270400294543351325460373797879797307417826519885599150805719595712885617828046881878385776813418296420909014797751641180408848778397954867200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (3303868385135200147271675662730186898939898653708913259942799575402859797856442808914023440939192888406709148210454507398875820590204424389198977433600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (4967022229620815054993272052026338439434780481464847593055110627398292337323464598936950770025532799360632120956575633386971210476136630059473838227 : Int) * (3303868385135200147271675662730186898939898653708913259942799575402859797856442808914023440939192888406709148210454507398875820590204424389198977433600000000000 : Int) = (4967022229620815054993272052026338439434780481464847593055110627398292337323464598936950770025532799360632120956575633386971210476136630059473838227 : Int) * 1 * 6607736770270400294543351325460373797879797307417826519885599150805719595712885617828046881878385776813418296420909014797751641180408848778397954867200000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G014082P02LogY) * q11EdgeS004G014082P02LogP6) / ((1 : Rat) - (q11EdgeS004G014082P02LogY ^ 2)))) = N3.frac (4967022229620815054993272052026338439434780481464847593055110627398292337323464598936950770025532799360632120956575633386971210476136630059473838227) (3303868385135200147271675662730186898939898653708913259942799575402859797856442808914023440939192888406709148210454507398875820590204424389198977433600000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS004G014082P02LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS004G014082P02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS004G014082P02LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G014082P02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((434885405215 : Int) * 1099511627776 - (869770810429 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS004G014082P02LogUp - q11EdgeS004G014082P02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (869770810429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (869770810429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (869770810429 : Int) = (1 : Int) * 1099511627776 * (869770810429 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G014082P02LogUp - q11EdgeS004G014082P02LogDown) / q11EdgeS004G014082P02LogDown) = N3.frac (1) (869770810429) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (133008321377108422035174324301091853589131691978083693279582710280259594952864130500470366999910170292076273632893839930980420271337890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (3303868385135200147271675662730186898939898653708913259942799575402859797856442808914023440939192888406709148210454507398875820590204424389198977433600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (50879573131082082267983805206044878243674439267117264203119113461204040886989219257275960990463570481463320882440999413942687637089148135593664252477440000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-31176039219214740952473746216483551162191496554745779713841766962642493101469938909336948155529213636262344683834198445797821997477999592 : Int) * 3303868385135200147271675662730186898939898653708913259942799575402859797856442808914023440939192888406709148210454507398875820590204424389198977433600000000000 - (4967022229620815054993272052026338439434780481464847593055110627398292337323464598936950770025532799360632120956575633386971210476136630059473838227 : Int) * 133008321377108422035174324301091853589131691978083693279582710280259594952864130500470366999910170292076273632893839930980420271337890625) * (50879573131082082267983805206044878243674439267117264203119113461204040886989219257275960990463570481463320882440999413942687637089148135593664252477440000000000 : Int) = (-11925746832819535211075948506962179419971498711154720691888807103665878826959905061555464664721454588925414550261792649357949425195971938208781679893333219761163 : Int) * 133008321377108422035174324301091853589131691978083693279582710280259594952864130500470366999910170292076273632893839930980420271337890625 * 3303868385135200147271675662730186898939898653708913259942799575402859797856442808914023440939192888406709148210454507398875820590204424389198977433600000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G014082P02LogY * q11EdgeS004G014082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS004G014082P02LogY) * q11EdgeS004G014082P02LogP6) / ((1 : Rat) - (q11EdgeS004G014082P02LogY ^ 2))))) = N3.frac (-11925746832819535211075948506962179419971498711154720691888807103665878826959905061555464664721454588925414550261792649357949425195971938208781679893333219761163) (50879573131082082267983805206044878243674439267117264203119113461204040886989219257275960990463570481463320882440999413942687637089148135593664252477440000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G014082P02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (50879573131082082267983805206044878243674439267117264203119113461204040886989219257275960990463570481463320882440999413942687637089148135593664252477440000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (2484354156791117298241396738576410070491915979839710166167925461972853558935020471546677782737479027415201214962939424508920294779743561308284387328000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-11925746832819535211075948506962179419971498711154720691888807103665878826959905061555464664721454588925414550261792649357949425195971938208781679893333219761163 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 50879573131082082267983805206044878243674439267117264203119113461204040886989219257275960990463570481463320882440999413942687637089148135593664252477440000000000) * (2484354156791117298241396738576410070491915979839710166167925461972853558935020471546677782737479027415201214962939424508920294779743561308284387328000000000000000000000 : Int) = (2861734301513020154973793033821198976260194906977403660566651207591674888230659178480536329739037732700779455808375079094905742554499449466706916066681830134463930626177 : Int) * 50879573131082082267983805206044878243674439267117264203119113461204040886989219257275960990463570481463320882440999413942687637089148135593664252477440000000000 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G014082P02LogY * q11EdgeS004G014082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS004G014082P02LogY) * q11EdgeS004G014082P02LogP6) / ((1 : Rat) - (q11EdgeS004G014082P02LogY ^ 2))))) + ((q11EdgeS004G014082P02LogK : Rat) * L2.lo)) = N3.frac (2861734301513020154973793033821198976260194906977403660566651207591674888230659178480536329739037732700779455808375079094905742554499449466706916066681830134463930626177) (2484354156791117298241396738576410070491915979839710166167925461972853558935020471546677782737479027415201214962939424508920294779743561308284387328000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (133008321377108422035174324301091853589131691978083693279582710280259594952864130500470366999910170292076273632893839930980420271337890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3303868385135200147271675662730186898939898653708913259942799575402859797856442808914023440939192888406709148210454507398875820590204424389198977433600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (254397865655410411339919026030224391218372196335586321015595567306020204434946096286379804952317852407316604412204997069713438185445740677968321262387200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-31176039219214740952473746216483551162191496554745779713841766962642493101469938909336948155529213636262344683834198445797821997477999592 : Int) * 3303868385135200147271675662730186898939898653708913259942799575402859797856442808914023440939192888406709148210454507398875820590204424389198977433600000000000 + (4967022229620815054993272052026338439434780481464847593055110627398292337323464598936950770025532799360632120956575633386971210476136630059473838227 : Int) * 133008321377108422035174324301091853589131691978083693279582710280259594952864130500470366999910170292076273632893839930980420271337890625) * (254397865655410411339919026030224391218372196335586321015595567306020204434946096286379804952317852407316604412204997069713438185445740677968321262387200000000000 : Int) = (-59628734163332754632018137016341933203845437436100647265298448988998907098180188287829509775370982526043140700207425900162434478438266124630583358437507127718857 : Int) * 133008321377108422035174324301091853589131691978083693279582710280259594952864130500470366999910170292076273632893839930980420271337890625 * 3303868385135200147271675662730186898939898653708913259942799575402859797856442808914023440939192888406709148210454507398875820590204424389198977433600000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G014082P02LogY * q11EdgeS004G014082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS004G014082P02LogY) * q11EdgeS004G014082P02LogP6) / ((1 : Rat) - (q11EdgeS004G014082P02LogY ^ 2))))) = N3.frac (-59628734163332754632018137016341933203845437436100647265298448988998907098180188287829509775370982526043140700207425900162434478438266124630583358437507127718857) (254397865655410411339919026030224391218372196335586321015595567306020204434946096286379804952317852407316604412204997069713438185445740677968321262387200000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (254397865655410411339919026030224391218372196335586321015595567306020204434946096286379804952317852407316604412204997069713438185445740677968321262387200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (869770810429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (254397865655410411339919026030224391218372196335586321015595567306020204434946096286379804952317852407316604412204997069713438185445740677968321262387200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-59628734163332754632018137016341933203845437436100647265298448988998907098180188287829509775370982526043140700207425900162434478438266124630583358437507127718857 : Int) * 869770810429 + (1 : Int) * 254397865655410411339919026030224391218372196335586321015595567306020204434946096286379804952317852407316604412204997069713438185445740677968321262387200000000000) * (254397865655410411339919026030224391218372196335586321015595567306020204434946096286379804952317852407316604412204997069713438185445740677968321262387200000000000 : Int) = (-59628734163040266240127941378230066587765008601152888756199945303168915302887640215016577627131112400535694010240189618208731488438435185862336735000707127718857 : Int) * 254397865655410411339919026030224391218372196335586321015595567306020204434946096286379804952317852407316604412204997069713438185445740677968321262387200000000000 * 869770810429 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G014082P02LogY * q11EdgeS004G014082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS004G014082P02LogY) * q11EdgeS004G014082P02LogP6) / ((1 : Rat) - (q11EdgeS004G014082P02LogY ^ 2))))) + ((q11EdgeS004G014082P02LogUp - q11EdgeS004G014082P02LogDown) / q11EdgeS004G014082P02LogDown)) = N3.frac (-59628734163040266240127941378230066587765008601152888756199945303168915302887640215016577627131112400535694010240189618208731488438435185862336735000707127718857) (254397865655410411339919026030224391218372196335586321015595567306020204434946096286379804952317852407316604412204997069713438185445740677968321262387200000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G014082P02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (254397865655410411339919026030224391218372196335586321015595567306020204434946096286379804952317852407316604412204997069713438185445740677968321262387200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (2484354156791117298241396738576410070491915979839710166167925461972853558935020471546677782737479027415201214962939424508920294779743561308284387328000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-59628734163040266240127941378230066587765008601152888756199945303168915302887640215016577627131112400535694010240189618208731488438435185862336735000707127718857 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 254397865655410411339919026030224391218372196335586321015595567306020204434946096286379804952317852407316604412204997069713438185445740677968321262387200000000000) * (2484354156791117298241396738576410070491915979839710166167925461972853558935020471546677782737479027415201214962939424508920294779743561308284387328000000000000000000000 : Int) = (2861734301523346422705830112804515883826330873839524397731503108058780859655884532263473694049057778957265181892099779616347625819790801999138542442041697834101573619583 : Int) * 254397865655410411339919026030224391218372196335586321015595567306020204434946096286379804952317852407316604412204997069713438185445740677968321262387200000000000 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G014082P02LogY * q11EdgeS004G014082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS004G014082P02LogY) * q11EdgeS004G014082P02LogP6) / ((1 : Rat) - (q11EdgeS004G014082P02LogY ^ 2))))) + ((q11EdgeS004G014082P02LogUp - q11EdgeS004G014082P02LogDown) / q11EdgeS004G014082P02LogDown)) + ((q11EdgeS004G014082P02LogK : Rat) * L2.hi)) = N3.frac (2861734301523346422705830112804515883826330873839524397731503108058780859655884532263473694049057778957265181892099779616347625819790801999138542442041697834101573619583) (2484354156791117298241396738576410070491915979839710166167925461972853558935020471546677782737479027415201214962939424508920294779743561308284387328000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (2484354156791117298241396738576410070491915979839710166167925461972853558935020471546677782737479027415201214962939424508920294779743561308284387328000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1266530430662 : Int) * 2484354156791117298241396738576410070491915979839710166167925461972853558935020471546677782737479027415201214962939424508920294779743561308284387328000000000000000000000 ≤ (2861734301513020154973793033821198976260194906977403660566651207591674888230659178480536329739037732700779455808375079094905742554499449466706916066681830134463930626177 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1411506535296854692093032349791558949842172393937434236765022953644061978809280839027472893350704727448633456491302977367078938331751171891690959091165319947012225892352 rfl
  have hInt115 : (2861734301513020154973793033821198976260194906977403660566651207591674888230659178480536329739037732700779455808375079094905742554499449466706916066681830134463930626177 : Int) * 1099511627776 < ((1266530430662 : Int)+1) * 2484354156791117298241396738576410070491915979839710166167925461972853558935020471546677782737479027415201214962939424508920294779743561308284387328000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1072847621494262606148364388784851120649743585902275929402902508328791580125739632519204889386774299966567758471636447141841356447992389416593428236834680052987774107647 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G014082P02LogY * q11EdgeS004G014082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS004G014082P02LogY) * q11EdgeS004G014082P02LogP6) / ((1 : Rat) - (q11EdgeS004G014082P02LogY ^ 2))))) + ((q11EdgeS004G014082P02LogK : Rat) * L2.lo))) = N3.frac (1266530430662) 1099511627776 := root129_rdn_cert (1266530430662 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (2484354156791117298241396738576410070491915979839710166167925461972853558935020471546677782737479027415201214962939424508920294779743561308284387328000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1266530430668 : Int)-1) * 2484354156791117298241396738576410070491915979839710166167925461972853558935020471546677782737479027415201214962939424508920294779743561308284387328000000000000000000000 < (2861734301523346422705830112804515883826330873839524397731503108058780859655884532263473694049057778957265181892099779616347625819790801999138542442041697834101573619583 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 343587194244140698221100842614195896492559170310255742480217029419065589637119288455352146322745473998034513065286914425946530263590712745251934663754812990804520337407 rfl
  have hInt119 : (2861734301523346422705830112804515883826330873839524397731503108058780859655884532263473694049057778957265181892099779616347625819790801999138542442041697834101573619583 : Int) * 1099511627776 ≤ (1266530430668 : Int) * 2484354156791117298241396738576410070491915979839710166167925461972853558935020471546677782737479027415201214962939424508920294779743561308284387328000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2140766962546976600020295895962214173999356809529454423687708432553787969297901183091325636414733553417166701897652510082973764516152848563032452664245187009195479662592 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G014082P02LogY * q11EdgeS004G014082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS004G014082P02LogY) * q11EdgeS004G014082P02LogP6) / ((1 : Rat) - (q11EdgeS004G014082P02LogY ^ 2))))) + ((q11EdgeS004G014082P02LogUp - q11EdgeS004G014082P02LogDown) / q11EdgeS004G014082P02LogDown)) + ((q11EdgeS004G014082P02LogK : Rat) * L2.hi))) = N3.frac (1266530430668) 1099511627776 := root129_rup_cert (1266530430668 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G014082P02LogPositive.lo = N3.frac (633265215331) (549755813888) := rfl
  have hBridge122 : q11EdgeS004G014082P02LogPositive.hi = N3.frac (316632607667) (274877906944) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1266530430662 : Int) * 549755813888 = (633265215331 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G014082P02LogY * q11EdgeS004G014082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS004G014082P02LogY) * q11EdgeS004G014082P02LogP6) / ((1 : Rat) - (q11EdgeS004G014082P02LogY ^ 2))))) + ((q11EdgeS004G014082P02LogK : Rat) * L2.lo))) = q11EdgeS004G014082P02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1266530430668 : Int) * 274877906944 = (316632607667 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G014082P02LogY * q11EdgeS004G014082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS004G014082P02LogY) * q11EdgeS004G014082P02LogP6) / ((1 : Rat) - (q11EdgeS004G014082P02LogY ^ 2))))) + ((q11EdgeS004G014082P02LogUp - q11EdgeS004G014082P02LogDown) / q11EdgeS004G014082P02LogDown)) + ((q11EdgeS004G014082P02LogK : Rat) * L2.hi))) = q11EdgeS004G014082P02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G014082P02LogValue : QI := ⟨((633265215331 : Rat) / 549755813888), ((316632607667 : Rat) / 274877906944)⟩
theorem q11EdgeS004G014082P02LogValue_exact : logI q11EdgeS004G014082P02LogArgument = q11EdgeS004G014082P02LogValue := by
  refine q11LogI082_exact q11EdgeS004G014082P02LogArgument q11EdgeS004G014082P02LogK q11EdgeS004G014082P02LogPositive q11EdgeS004G014082P02LogValue q11EdgeS004G014082P02LogK_exact q11EdgeS004G014082P02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G014082P02LogArgument = N3.frac (99358343202556054459156984287264811224760681) (31400701299075361992158195195706792025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (31400701299075361992158195195706792025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 31400701299075361992158195195706792024999999 rfl
  have hInt7 : (0 : Int) * 31400701299075361992158195195706792025000000 < (99358343202556054459156984287264811224760681 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 99358343202556054459156984287264811224760680 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G014082P02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G014082P02LogPositive.lo = N3.frac (633265215331) (549755813888) := rfl
  have hBridge10 : q11EdgeS004G014082P02LogPositive.hi = N3.frac (316632607667) (274877906944) := rfl
  have hBridge11 : q11EdgeS004G014082P02LogValue.lo = N3.frac (633265215331) (549755813888) := rfl
  have hBridge12 : q11EdgeS004G014082P02LogValue.hi = N3.frac (316632607667) (274877906944) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (633265215331 : Int) * 549755813888 = (633265215331 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS004G014082P02LogPositive.lo = q11EdgeS004G014082P02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (316632607667 : Int) * 274877906944 = (316632607667 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS004G014082P02LogPositive.hi = q11EdgeS004G014082P02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G014082P02AtanMagnitude : Rat := ((9139517910401486274541 : Rat) / 3978386050650000000000)
def q11EdgeS004G014082P02AtanReduced : Rat := ((3978386050650000000000 : Rat) / 9139517910401486274541)
def q11EdgeS004G014082P02AtanRatio : Rat := ((-1182745809101486274541 : Rat) / 22257421871452972549082)
def q11EdgeS004G014082P02AtanDown : Rat := ((-7303422075 : Rat) / 137438953472)
def q11EdgeS004G014082P02AtanUp : Rat := ((-58427376599 : Rat) / 1099511627776)
def q11EdgeS004G014082P02AtanIndex : Nat := 2
theorem q11EdgeS004G014082P02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G014082P02AtanArgument = q11EdgeS004G014082P02AtanMagnitude := by
  have hBridge1 : q11EdgeS004G014082P02AtanArgument = N3.frac (9139517910401486274541) (3978386050650000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (3978386050650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3978386050649999999999 rfl
  have hInt5 : (0 : Int) * 3978386050650000000000 ≤ (9139517910401486274541 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9139517910401486274541 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G014082P02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G014082P02AtanMagnitude = N3.frac (9139517910401486274541) (3978386050650000000000) := rfl
  have hInt8 : (3978386050650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3978386050650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (9139517910401486274541 : Int) * 3978386050650000000000 = (9139517910401486274541 : Int) * 3978386050650000000000 := rfl
  have hBridge11 : q11EdgeS004G014082P02AtanArgument = q11EdgeS004G014082P02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G014082P02AtanReduced_exact : q11AtanPArg082 q11EdgeS004G014082P02AtanMagnitude = q11EdgeS004G014082P02AtanReduced := by
  have hBridge1 : q11EdgeS004G014082P02AtanMagnitude = N3.frac (9139517910401486274541) (3978386050650000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (3978386050650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3978386050649999999999 rfl
  have hInt5 : (1 : Int) * 3978386050650000000000 < (9139517910401486274541 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5161131859751486274540 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G014082P02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (3978386050650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (9139517910401486274541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (9139517910401486274541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 3978386050650000000000 * (9139517910401486274541 : Int) = (3978386050650000000000 : Int) * 1 * (9139517910401486274541 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G014082P02AtanMagnitude) = N3.frac (3978386050650000000000) (9139517910401486274541) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G014082P02AtanReduced = N3.frac (3978386050650000000000) (9139517910401486274541) := rfl
  have hInt14 : (9139517910401486274541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9139517910401486274541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3978386050650000000000 : Int) * 9139517910401486274541 = (3978386050650000000000 : Int) * 9139517910401486274541 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G014082P02AtanMagnitude) = q11EdgeS004G014082P02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G014082P02AtanIndex_exact : atIdx q11EdgeS004G014082P02AtanReduced = q11EdgeS004G014082P02AtanIndex := by
  have hBridge1 : q11EdgeS004G014082P02AtanReduced = N3.frac (3978386050650000000000) (9139517910401486274541) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (9139517910401486274541 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9139517910401486274540 rfl
  have hInt12 : (1 : Int) * 9139517910401486274541 ≤ (3978386050650000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 22687570494798513725459 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G014082P02AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (9139517910401486274541 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9139517910401486274540 rfl
  have hInt24 : (3 : Int) * 9139517910401486274541 ≤ (3978386050650000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4408534673995541176377 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G014082P02AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (9139517910401486274541 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9139517910401486274540 rfl
  have hInt35 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt36 : (3978386050650000000000 : Int) * 8 < (5 : Int) * 9139517910401486274541 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13870501146807431372704 rfl
  have hBridge37 : q11EdgeS004G014082P02AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS004G014082P02AtanIndex]
theorem q11EdgeS004G014082P02AtanRatio_exact : (q11EdgeS004G014082P02AtanReduced - (q11EdgeS004G014082P02AtanIndex : Rat) / 4) / (1 + q11EdgeS004G014082P02AtanReduced * ((q11EdgeS004G014082P02AtanIndex : Rat) / 4)) = q11EdgeS004G014082P02AtanRatio := by
  have hBridge1 : q11EdgeS004G014082P02AtanReduced = N3.frac (3978386050650000000000) (9139517910401486274541) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS004G014082P02AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS004G014082P02AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G014082P02AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G014082P02AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (9139517910401486274541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (18279035820802972549082 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((3978386050650000000000 : Int) * 2 - (1 : Int) * 9139517910401486274541) * (18279035820802972549082 : Int) = (-1182745809101486274541 : Int) * 9139517910401486274541 * 2 := rfl
  have hBridge16 : (q11EdgeS004G014082P02AtanReduced - ((q11EdgeS004G014082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (-1182745809101486274541) (18279035820802972549082) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (9139517910401486274541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (9139517910401486274541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3978386050650000000000 : Int) * (1 : Int) * (9139517910401486274541 : Int) = (1989193025325000000000 : Int) * 9139517910401486274541 * 2 := rfl
  have hBridge22 : (q11EdgeS004G014082P02AtanReduced * ((q11EdgeS004G014082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (1989193025325000000000) (9139517910401486274541) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (9139517910401486274541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9139517910401486274541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 9139517910401486274541 + (1989193025325000000000 : Int) * 1) * (9139517910401486274541 : Int) = (11128710935726486274541 : Int) * 1 * 9139517910401486274541 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G014082P02AtanReduced * ((q11EdgeS004G014082P02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (11128710935726486274541) (9139517910401486274541) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (18279035820802972549082 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (9139517910401486274541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (22257421871452972549082 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11128710935726486274541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-1182745809101486274541 : Int) * 9139517910401486274541 * (22257421871452972549082 : Int) = (-1182745809101486274541 : Int) * 18279035820802972549082 * (11128710935726486274541 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G014082P02AtanReduced - ((q11EdgeS004G014082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G014082P02AtanReduced * ((q11EdgeS004G014082P02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-1182745809101486274541) (22257421871452972549082) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G014082P02AtanRatio = N3.frac (-1182745809101486274541) (22257421871452972549082) := rfl
  have hInt35 : (22257421871452972549082 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (22257421871452972549082 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-1182745809101486274541 : Int) * 22257421871452972549082 = (-1182745809101486274541 : Int) * 22257421871452972549082 := rfl
  have hBridge38 : ((q11EdgeS004G014082P02AtanReduced - ((q11EdgeS004G014082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G014082P02AtanReduced * ((q11EdgeS004G014082P02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G014082P02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G014082P02AtanDown_exact : rdn q11EdgeS004G014082P02AtanRatio = q11EdgeS004G014082P02AtanDown := by
  have hBridge1 : q11EdgeS004G014082P02AtanRatio = N3.frac (-1182745809101486274541) (22257421871452972549082) := rfl
  have hInt2 : 0 < (22257421871452972549082 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-58427376600 : Int) * 22257421871452972549082 ≤ (-1182745809101486274541 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18042286613179061030384 rfl
  have hInt4 : (-1182745809101486274541 : Int) * 1099511627776 < ((-58427376600 : Int)+1) * 22257421871452972549082 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4215135258273911518697 rfl
  have hBridge5 : (rdn q11EdgeS004G014082P02AtanRatio) = N3.frac (-58427376600) 1099511627776 := root129_rdn_cert (-58427376600 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G014082P02AtanDown = N3.frac (-7303422075) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-58427376600 : Int) * 137438953472 = (-7303422075 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G014082P02AtanRatio) = q11EdgeS004G014082P02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G014082P02AtanUp_exact : rup q11EdgeS004G014082P02AtanRatio = q11EdgeS004G014082P02AtanUp := by
  have hBridge1 : q11EdgeS004G014082P02AtanRatio = N3.frac (-1182745809101486274541) (22257421871452972549082) := rfl
  have hInt2 : 0 < (22257421871452972549082 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-58427376599 : Int)-1) * 22257421871452972549082 < (-1182745809101486274541 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18042286613179061030383 rfl
  have hInt4 : (-1182745809101486274541 : Int) * 1099511627776 ≤ (-58427376599 : Int) * 22257421871452972549082 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4215135258273911518698 rfl
  have hBridge5 : (rup q11EdgeS004G014082P02AtanRatio) = N3.frac (-58427376599) 1099511627776 := root129_rup_cert (-58427376599 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G014082P02AtanUp = N3.frac (-58427376599) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-58427376599 : Int) * 1099511627776 = (-58427376599 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G014082P02AtanRatio) = q11EdgeS004G014082P02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G014082P02AtanH0 : Rat := ((185003878842439037331441648241771937944828601579103657629634809210616284572900587383172257517717605472693735668273 : Rat) / (77 * 2 ^ 370))
def q11EdgeS004G014082P02AtanH1 : Rat := ((9786659668820163623441320437430574756669182010215362852465595133407380311977350156258010997 : Rat) / (231 * 2 ^ 296))
def q11EdgeS004G014082P02AtanH2 : Rat := ((517934488426111223523314059313690845609422652267352590701415793550533 : Rat) / (385 * 2 ^ 222))
def q11EdgeS004G014082P02AtanH3 : Rat := ((3916330804469413583965728938927232833322957591 : Rat) / (77 * 2 ^ 148))
def q11EdgeS004G014082P02AtanH4 : Rat := ((207304065480214013651999 : Rat) / (99 * 2 ^ 74))
def q11EdgeS004G014082P02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G014082P02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G014082P02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G014082P02AtanP1 : Rat := ((53339974005597305625 : Rat) / (1 * 2 ^ 74))
def q11EdgeS004G014082P02AtanP2 : Rat := ((2845152826917796273046437330259656640625 : Rat) / (1 * 2 ^ 148))
def q11EdgeS004G014082P02AtanP3 : Rat := ((151760377829746943263685500480406358014737202575138916015625 : Rat) / (1 * 2 ^ 222))
def q11EdgeS004G014082P02AtanP4 : Rat := ((8094894608518327596743027597658245356010692712192295203532210633520660400390625 : Rat) / (1 * 2 ^ 296))
def q11EdgeS004G014082P02AtanP5 : Rat := ((431781467996417371659797384713215748227133826549155287034833263378906916667355533356571197509765625 : Rat) / (1 * 2 ^ 370))
def q11EdgeS004G014082P02AtanP6 : Rat := ((23031212279027547537069033780110024954641435922042772677371904590084608879504772989009235785051374278128147125244140625 : Rat) / (1 * 2 ^ 444))
theorem q11EdgeS004G014082P02AtanH6_exact : hsum (-q11EdgeS004G014082P02AtanDown ^ 2) 6 0 = q11EdgeS004G014082P02AtanH6 := by
  have hBridge1 : q11EdgeS004G014082P02AtanDown = N3.frac (-7303422075) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-7303422075 : Int) * (-7303422075 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (53339974005597305625 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS004G014082P02AtanDown * q11EdgeS004G014082P02AtanDown) = N3.frac (53339974005597305625) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G014082P02AtanDown ^ 2) = (q11EdgeS004G014082P02AtanDown * q11EdgeS004G014082P02AtanDown) := pow_two q11EdgeS004G014082P02AtanDown
  have hBridge8 : (q11EdgeS004G014082P02AtanDown ^ 2) = N3.frac (53339974005597305625) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G014082P02AtanDown ^ 2)) = N3.frac (-53339974005597305625) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (53339974005597305625) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G014082P02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G014082P02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G014082P02AtanH5_exact : hsum (-q11EdgeS004G014082P02AtanDown ^ 2) 5 1 = q11EdgeS004G014082P02AtanH5 := by
  have hBridge1 : q11EdgeS004G014082P02AtanDown = N3.frac (-7303422075) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-7303422075 : Int) * (-7303422075 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (53339974005597305625 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS004G014082P02AtanDown * q11EdgeS004G014082P02AtanDown) = N3.frac (53339974005597305625) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G014082P02AtanDown ^ 2) = (q11EdgeS004G014082P02AtanDown * q11EdgeS004G014082P02AtanDown) := pow_two q11EdgeS004G014082P02AtanDown
  have hBridge8 : (q11EdgeS004G014082P02AtanDown ^ 2) = N3.frac (53339974005597305625) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G014082P02AtanDown ^ 2)) = N3.frac (-53339974005597305625) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (53339974005597305625) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G014082P02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G014082P02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-53339974005597305625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G014082P02AtanDown ^ 2)) * q11EdgeS004G014082P02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G014082P02AtanDown ^ 2)) * q11EdgeS004G014082P02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G014082P02AtanDown ^ 2)) * q11EdgeS004G014082P02AtanH6)) = q11EdgeS004G014082P02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G014082P02AtanDown ^ 2) 5 0 q11EdgeS004G014082P02AtanH6 q11EdgeS004G014082P02AtanH5 q11EdgeS004G014082P02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_7dda1f0f3207b25c : q11EdgeS004G014082P02AtanH4 = N3.frac (207304065480214013651999) (((99 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS004G014082P02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G014082P02AtanH4_exact : hsum (-q11EdgeS004G014082P02AtanDown ^ 2) 4 2 = q11EdgeS004G014082P02AtanH4 := by
  have hBridge1 : q11EdgeS004G014082P02AtanDown = N3.frac (-7303422075) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-7303422075 : Int) * (-7303422075 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (53339974005597305625 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS004G014082P02AtanDown * q11EdgeS004G014082P02AtanDown) = N3.frac (53339974005597305625) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G014082P02AtanDown ^ 2) = (q11EdgeS004G014082P02AtanDown * q11EdgeS004G014082P02AtanDown) := pow_two q11EdgeS004G014082P02AtanDown
  have hBridge8 : (q11EdgeS004G014082P02AtanDown ^ 2) = N3.frac (53339974005597305625) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G014082P02AtanDown ^ 2)) = N3.frac (-53339974005597305625) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (53339974005597305625) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G014082P02AtanH4 = N3.frac (207304065480214013651999) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_7dda1f0f3207b25c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G014082P02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-53339974005597305625 : Int) * (1 : Int) * (((11 * 2 ^ 74 : Nat) : Int) : Int) = (-53339974005597305625 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G014082P02AtanDown ^ 2)) * q11EdgeS004G014082P02AtanH5) = N3.frac (-53339974005597305625) (((11 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 74 : Nat) : Int) + (-53339974005597305625 : Int) * 9) * (((99 * 2 ^ 74 : Nat) : Int) : Int) = (207304065480214013651999 : Int) * 9 * ((11 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G014082P02AtanDown ^ 2)) * q11EdgeS004G014082P02AtanH5)) = N3.frac (207304065480214013651999) (((99 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (207304065480214013651999 : Int) * ((99 * 2 ^ 74 : Nat) : Int) = (207304065480214013651999 : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G014082P02AtanDown ^ 2)) * q11EdgeS004G014082P02AtanH5)) = q11EdgeS004G014082P02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G014082P02AtanDown ^ 2) 4 1 q11EdgeS004G014082P02AtanH5 q11EdgeS004G014082P02AtanH4 q11EdgeS004G014082P02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_e883ce47ead528f1 : q11EdgeS004G014082P02AtanH3 = N3.frac (3916330804469413583965728938927232833322957591) (((77 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS004G014082P02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G014082P02AtanH3_exact : hsum (-q11EdgeS004G014082P02AtanDown ^ 2) 3 3 = q11EdgeS004G014082P02AtanH3 := by
  have hBridge1 : q11EdgeS004G014082P02AtanDown = N3.frac (-7303422075) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-7303422075 : Int) * (-7303422075 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (53339974005597305625 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS004G014082P02AtanDown * q11EdgeS004G014082P02AtanDown) = N3.frac (53339974005597305625) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G014082P02AtanDown ^ 2) = (q11EdgeS004G014082P02AtanDown * q11EdgeS004G014082P02AtanDown) := pow_two q11EdgeS004G014082P02AtanDown
  have hBridge8 : (q11EdgeS004G014082P02AtanDown ^ 2) = N3.frac (53339974005597305625) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G014082P02AtanDown ^ 2)) = N3.frac (-53339974005597305625) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (53339974005597305625) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G014082P02AtanH3 = N3.frac (3916330804469413583965728938927232833322957591) (((77 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_e883ce47ead528f1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G014082P02AtanH4 = N3.frac (207304065480214013651999) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_7dda1f0f3207b25c
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-53339974005597305625 : Int) * (207304065480214013651999 : Int) * (((11 * 2 ^ 148 : Nat) : Int) : Int) = (-1228621495996584134936782436982684532799375 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G014082P02AtanDown ^ 2)) * q11EdgeS004G014082P02AtanH4) = N3.frac (-1228621495996584134936782436982684532799375) (((11 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 148 : Nat) : Int) + (-1228621495996584134936782436982684532799375 : Int) * 7) * (((77 * 2 ^ 148 : Nat) : Int) : Int) = (3916330804469413583965728938927232833322957591 : Int) * 7 * ((11 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G014082P02AtanDown ^ 2)) * q11EdgeS004G014082P02AtanH4)) = N3.frac (3916330804469413583965728938927232833322957591) (((77 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (3916330804469413583965728938927232833322957591 : Int) * ((77 * 2 ^ 148 : Nat) : Int) = (3916330804469413583965728938927232833322957591 : Int) * ((77 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G014082P02AtanDown ^ 2)) * q11EdgeS004G014082P02AtanH4)) = q11EdgeS004G014082P02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G014082P02AtanDown ^ 2) 3 2 q11EdgeS004G014082P02AtanH4 q11EdgeS004G014082P02AtanH3 q11EdgeS004G014082P02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_acb510db30502b66 : q11EdgeS004G014082P02AtanH2 = N3.frac (517934488426111223523314059313690845609422652267352590701415793550533) (((385 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS004G014082P02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G014082P02AtanH2_exact : hsum (-q11EdgeS004G014082P02AtanDown ^ 2) 2 4 = q11EdgeS004G014082P02AtanH2 := by
  have hBridge1 : q11EdgeS004G014082P02AtanDown = N3.frac (-7303422075) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-7303422075 : Int) * (-7303422075 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (53339974005597305625 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS004G014082P02AtanDown * q11EdgeS004G014082P02AtanDown) = N3.frac (53339974005597305625) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G014082P02AtanDown ^ 2) = (q11EdgeS004G014082P02AtanDown * q11EdgeS004G014082P02AtanDown) := pow_two q11EdgeS004G014082P02AtanDown
  have hBridge8 : (q11EdgeS004G014082P02AtanDown ^ 2) = N3.frac (53339974005597305625) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G014082P02AtanDown ^ 2)) = N3.frac (-53339974005597305625) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (53339974005597305625) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G014082P02AtanH2 = N3.frac (517934488426111223523314059313690845609422652267352590701415793550533) (((385 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_acb510db30502b66
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G014082P02AtanH3 = N3.frac (3916330804469413583965728938927232833322957591) (((77 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_e883ce47ead528f1
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-53339974005597305625 : Int) * (3916330804469413583965728938927232833322957591 : Int) * (((77 * 2 ^ 222 : Nat) : Int) : Int) = (-208896983307718504805196222287408971618475573310685911965740749375 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((77 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G014082P02AtanDown ^ 2)) * q11EdgeS004G014082P02AtanH3) = N3.frac (-208896983307718504805196222287408971618475573310685911965740749375) (((77 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 222 : Nat) : Int) + (-208896983307718504805196222287408971618475573310685911965740749375 : Int) * 5) * (((385 * 2 ^ 222 : Nat) : Int) : Int) = (517934488426111223523314059313690845609422652267352590701415793550533 : Int) * 5 * ((77 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G014082P02AtanDown ^ 2)) * q11EdgeS004G014082P02AtanH3)) = N3.frac (517934488426111223523314059313690845609422652267352590701415793550533) (((385 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (517934488426111223523314059313690845609422652267352590701415793550533 : Int) * ((385 * 2 ^ 222 : Nat) : Int) = (517934488426111223523314059313690845609422652267352590701415793550533 : Int) * ((385 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G014082P02AtanDown ^ 2)) * q11EdgeS004G014082P02AtanH3)) = q11EdgeS004G014082P02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G014082P02AtanDown ^ 2) 2 3 q11EdgeS004G014082P02AtanH3 q11EdgeS004G014082P02AtanH2 q11EdgeS004G014082P02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_b33c8f660d69db3a : q11EdgeS004G014082P02AtanH1 = N3.frac (9786659668820163623441320437430574756669182010215362852465595133407380311977350156258010997) (((231 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS004G014082P02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G014082P02AtanH1_exact : hsum (-q11EdgeS004G014082P02AtanDown ^ 2) 1 5 = q11EdgeS004G014082P02AtanH1 := by
  have hBridge1 : q11EdgeS004G014082P02AtanDown = N3.frac (-7303422075) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-7303422075 : Int) * (-7303422075 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (53339974005597305625 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS004G014082P02AtanDown * q11EdgeS004G014082P02AtanDown) = N3.frac (53339974005597305625) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G014082P02AtanDown ^ 2) = (q11EdgeS004G014082P02AtanDown * q11EdgeS004G014082P02AtanDown) := pow_two q11EdgeS004G014082P02AtanDown
  have hBridge8 : (q11EdgeS004G014082P02AtanDown ^ 2) = N3.frac (53339974005597305625) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G014082P02AtanDown ^ 2)) = N3.frac (-53339974005597305625) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (53339974005597305625) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G014082P02AtanH1 = N3.frac (9786659668820163623441320437430574756669182010215362852465595133407380311977350156258010997) (((231 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_b33c8f660d69db3a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G014082P02AtanH2 = N3.frac (517934488426111223523314059313690845609422652267352590701415793550533) (((385 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_acb510db30502b66
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((77 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-53339974005597305625 : Int) * (517934488426111223523314059313690845609422652267352590701415793550533 : Int) * (((77 * 2 ^ 296 : Nat) : Int) : Int) = (-5525322429850222241858146013185881130336544767318451240276926370193231044569247416529625 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((385 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G014082P02AtanDown ^ 2)) * q11EdgeS004G014082P02AtanH2) = N3.frac (-5525322429850222241858146013185881130336544767318451240276926370193231044569247416529625) (((77 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((231 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 296 : Nat) : Int) + (-5525322429850222241858146013185881130336544767318451240276926370193231044569247416529625 : Int) * 3) * (((231 * 2 ^ 296 : Nat) : Int) : Int) = (9786659668820163623441320437430574756669182010215362852465595133407380311977350156258010997 : Int) * 3 * ((77 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G014082P02AtanDown ^ 2)) * q11EdgeS004G014082P02AtanH2)) = N3.frac (9786659668820163623441320437430574756669182010215362852465595133407380311977350156258010997) (((231 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((231 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt31 : (((231 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt32 : (9786659668820163623441320437430574756669182010215362852465595133407380311977350156258010997 : Int) * ((231 * 2 ^ 296 : Nat) : Int) = (9786659668820163623441320437430574756669182010215362852465595133407380311977350156258010997 : Int) * ((231 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G014082P02AtanDown ^ 2)) * q11EdgeS004G014082P02AtanH2)) = q11EdgeS004G014082P02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G014082P02AtanDown ^ 2) 1 4 q11EdgeS004G014082P02AtanH2 q11EdgeS004G014082P02AtanH1 q11EdgeS004G014082P02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_544e6da27d90e4d7 : q11EdgeS004G014082P02AtanH0 = N3.frac (185003878842439037331441648241771937944828601579103657629634809210616284572900587383172257517717605472693735668273) (((77 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS004G014082P02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G014082P02AtanH0_exact : hsum (-q11EdgeS004G014082P02AtanDown ^ 2) 0 6 = q11EdgeS004G014082P02AtanH0 := by
  have hBridge1 : q11EdgeS004G014082P02AtanDown = N3.frac (-7303422075) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-7303422075 : Int) * (-7303422075 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (53339974005597305625 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS004G014082P02AtanDown * q11EdgeS004G014082P02AtanDown) = N3.frac (53339974005597305625) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G014082P02AtanDown ^ 2) = (q11EdgeS004G014082P02AtanDown * q11EdgeS004G014082P02AtanDown) := pow_two q11EdgeS004G014082P02AtanDown
  have hBridge8 : (q11EdgeS004G014082P02AtanDown ^ 2) = N3.frac (53339974005597305625) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G014082P02AtanDown ^ 2)) = N3.frac (-53339974005597305625) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (53339974005597305625) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G014082P02AtanH0 = N3.frac (185003878842439037331441648241771937944828601579103657629634809210616284572900587383172257517717605472693735668273) (((77 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_544e6da27d90e4d7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G014082P02AtanH1 = N3.frac (9786659668820163623441320437430574756669182010215362852465595133407380311977350156258010997) (((231 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_b33c8f660d69db3a
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((231 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt22 : (((77 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-53339974005597305625 : Int) * (9786659668820163623441320437430574756669182010215362852465595133407380311977350156258010997 : Int) * (((77 * 2 ^ 370 : Nat) : Int) : Int) = (-174006724112165021188117853873707989689216037219547535893669312755332639336059167053481106924637223968273319375 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((231 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G014082P02AtanDown ^ 2)) * q11EdgeS004G014082P02AtanH1) = N3.frac (-174006724112165021188117853873707989689216037219547535893669312755332639336059167053481106924637223968273319375) (((77 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((77 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 370 : Nat) : Int) + (-174006724112165021188117853873707989689216037219547535893669312755332639336059167053481106924637223968273319375 : Int) * 1) * (((77 * 2 ^ 370 : Nat) : Int) : Int) = (185003878842439037331441648241771937944828601579103657629634809210616284572900587383172257517717605472693735668273 : Int) * 1 * ((77 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G014082P02AtanDown ^ 2)) * q11EdgeS004G014082P02AtanH1)) = N3.frac (185003878842439037331441648241771937944828601579103657629634809210616284572900587383172257517717605472693735668273) (((77 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (185003878842439037331441648241771937944828601579103657629634809210616284572900587383172257517717605472693735668273 : Int) * ((77 * 2 ^ 370 : Nat) : Int) = (185003878842439037331441648241771937944828601579103657629634809210616284572900587383172257517717605472693735668273 : Int) * ((77 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G014082P02AtanDown ^ 2)) * q11EdgeS004G014082P02AtanH1)) = q11EdgeS004G014082P02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G014082P02AtanDown ^ 2) 0 5 q11EdgeS004G014082P02AtanH1 q11EdgeS004G014082P02AtanH0 q11EdgeS004G014082P02AtanH1_exact hBridge33
theorem q11EdgeS004G014082P02AtanP0_exact : (q11EdgeS004G014082P02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G014082P02AtanP0 := by
  have hBridge1 : q11EdgeS004G014082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G014082P02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_533145752859902a : q11EdgeS004G014082P02AtanP1 = N3.frac (53339974005597305625) (((1 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS004G014082P02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G014082P02AtanP1_exact : (q11EdgeS004G014082P02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G014082P02AtanP1 := by
  have hBridge1 : q11EdgeS004G014082P02AtanP1 = N3.frac (53339974005597305625) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_533145752859902a
  have hBridge2 : q11EdgeS004G014082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G014082P02AtanDown = N3.frac (-7303422075) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-7303422075 : Int) * (-7303422075 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (53339974005597305625 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS004G014082P02AtanDown * q11EdgeS004G014082P02AtanDown) = N3.frac (53339974005597305625) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G014082P02AtanDown ^ 2) = (q11EdgeS004G014082P02AtanDown * q11EdgeS004G014082P02AtanDown) := pow_two q11EdgeS004G014082P02AtanDown
  have hBridge10 : (q11EdgeS004G014082P02AtanDown ^ 2) = N3.frac (53339974005597305625) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (53339974005597305625 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (53339974005597305625 : Int) * 1 * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G014082P02AtanP0 * (q11EdgeS004G014082P02AtanDown ^ 2)) = N3.frac (53339974005597305625) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (53339974005597305625 : Int) * ((1 * 2 ^ 74 : Nat) : Int) = (53339974005597305625 : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G014082P02AtanP0 * (q11EdgeS004G014082P02AtanDown ^ 2)) = q11EdgeS004G014082P02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G014082P02AtanDown ^ 2) 0 q11EdgeS004G014082P02AtanP0 q11EdgeS004G014082P02AtanP1 q11EdgeS004G014082P02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_5d09754c14b1394f : q11EdgeS004G014082P02AtanP2 = N3.frac (2845152826917796273046437330259656640625) (((1 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS004G014082P02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G014082P02AtanP2_exact : (q11EdgeS004G014082P02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G014082P02AtanP2 := by
  have hBridge1 : q11EdgeS004G014082P02AtanP2 = N3.frac (2845152826917796273046437330259656640625) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_5d09754c14b1394f
  have hBridge2 : q11EdgeS004G014082P02AtanP1 = N3.frac (53339974005597305625) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_533145752859902a
  have hBridge3 : q11EdgeS004G014082P02AtanDown = N3.frac (-7303422075) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-7303422075 : Int) * (-7303422075 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (53339974005597305625 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS004G014082P02AtanDown * q11EdgeS004G014082P02AtanDown) = N3.frac (53339974005597305625) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G014082P02AtanDown ^ 2) = (q11EdgeS004G014082P02AtanDown * q11EdgeS004G014082P02AtanDown) := pow_two q11EdgeS004G014082P02AtanDown
  have hBridge10 : (q11EdgeS004G014082P02AtanDown ^ 2) = N3.frac (53339974005597305625) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (53339974005597305625 : Int) * (53339974005597305625 : Int) * (((1 * 2 ^ 148 : Nat) : Int) : Int) = (2845152826917796273046437330259656640625 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G014082P02AtanP1 * (q11EdgeS004G014082P02AtanDown ^ 2)) = N3.frac (2845152826917796273046437330259656640625) (((1 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2845152826917796273046437330259656640625 : Int) * ((1 * 2 ^ 148 : Nat) : Int) = (2845152826917796273046437330259656640625 : Int) * ((1 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G014082P02AtanP1 * (q11EdgeS004G014082P02AtanDown ^ 2)) = q11EdgeS004G014082P02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G014082P02AtanDown ^ 2) 1 q11EdgeS004G014082P02AtanP1 q11EdgeS004G014082P02AtanP2 q11EdgeS004G014082P02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_a7b11ba298f7fe15 : q11EdgeS004G014082P02AtanP3 = N3.frac (151760377829746943263685500480406358014737202575138916015625) (((1 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS004G014082P02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G014082P02AtanP3_exact : (q11EdgeS004G014082P02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G014082P02AtanP3 := by
  have hBridge1 : q11EdgeS004G014082P02AtanP3 = N3.frac (151760377829746943263685500480406358014737202575138916015625) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_a7b11ba298f7fe15
  have hBridge2 : q11EdgeS004G014082P02AtanP2 = N3.frac (2845152826917796273046437330259656640625) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_5d09754c14b1394f
  have hBridge3 : q11EdgeS004G014082P02AtanDown = N3.frac (-7303422075) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-7303422075 : Int) * (-7303422075 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (53339974005597305625 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS004G014082P02AtanDown * q11EdgeS004G014082P02AtanDown) = N3.frac (53339974005597305625) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G014082P02AtanDown ^ 2) = (q11EdgeS004G014082P02AtanDown * q11EdgeS004G014082P02AtanDown) := pow_two q11EdgeS004G014082P02AtanDown
  have hBridge10 : (q11EdgeS004G014082P02AtanDown ^ 2) = N3.frac (53339974005597305625) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2845152826917796273046437330259656640625 : Int) * (53339974005597305625 : Int) * (((1 * 2 ^ 222 : Nat) : Int) : Int) = (151760377829746943263685500480406358014737202575138916015625 : Int) * ((1 * 2 ^ 148 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G014082P02AtanP2 * (q11EdgeS004G014082P02AtanDown ^ 2)) = N3.frac (151760377829746943263685500480406358014737202575138916015625) (((1 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (151760377829746943263685500480406358014737202575138916015625 : Int) * ((1 * 2 ^ 222 : Nat) : Int) = (151760377829746943263685500480406358014737202575138916015625 : Int) * ((1 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G014082P02AtanP2 * (q11EdgeS004G014082P02AtanDown ^ 2)) = q11EdgeS004G014082P02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G014082P02AtanDown ^ 2) 2 q11EdgeS004G014082P02AtanP2 q11EdgeS004G014082P02AtanP3 q11EdgeS004G014082P02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_22d70a31a887f3eb : q11EdgeS004G014082P02AtanP4 = N3.frac (8094894608518327596743027597658245356010692712192295203532210633520660400390625) (((1 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS004G014082P02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G014082P02AtanP4_exact : (q11EdgeS004G014082P02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G014082P02AtanP4 := by
  have hBridge1 : q11EdgeS004G014082P02AtanP4 = N3.frac (8094894608518327596743027597658245356010692712192295203532210633520660400390625) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_22d70a31a887f3eb
  have hBridge2 : q11EdgeS004G014082P02AtanP3 = N3.frac (151760377829746943263685500480406358014737202575138916015625) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_a7b11ba298f7fe15
  have hBridge3 : q11EdgeS004G014082P02AtanDown = N3.frac (-7303422075) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-7303422075 : Int) * (-7303422075 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (53339974005597305625 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS004G014082P02AtanDown * q11EdgeS004G014082P02AtanDown) = N3.frac (53339974005597305625) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G014082P02AtanDown ^ 2) = (q11EdgeS004G014082P02AtanDown * q11EdgeS004G014082P02AtanDown) := pow_two q11EdgeS004G014082P02AtanDown
  have hBridge10 : (q11EdgeS004G014082P02AtanDown ^ 2) = N3.frac (53339974005597305625) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (151760377829746943263685500480406358014737202575138916015625 : Int) * (53339974005597305625 : Int) * (((1 * 2 ^ 296 : Nat) : Int) : Int) = (8094894608518327596743027597658245356010692712192295203532210633520660400390625 : Int) * ((1 * 2 ^ 222 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G014082P02AtanP3 * (q11EdgeS004G014082P02AtanDown ^ 2)) = N3.frac (8094894608518327596743027597658245356010692712192295203532210633520660400390625) (((1 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8094894608518327596743027597658245356010692712192295203532210633520660400390625 : Int) * ((1 * 2 ^ 296 : Nat) : Int) = (8094894608518327596743027597658245356010692712192295203532210633520660400390625 : Int) * ((1 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G014082P02AtanP3 * (q11EdgeS004G014082P02AtanDown ^ 2)) = q11EdgeS004G014082P02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G014082P02AtanDown ^ 2) 3 q11EdgeS004G014082P02AtanP3 q11EdgeS004G014082P02AtanP4 q11EdgeS004G014082P02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_bace9425a78036a5 : q11EdgeS004G014082P02AtanP5 = N3.frac (431781467996417371659797384713215748227133826549155287034833263378906916667355533356571197509765625) (((1 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS004G014082P02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G014082P02AtanP5_exact : (q11EdgeS004G014082P02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G014082P02AtanP5 := by
  have hBridge1 : q11EdgeS004G014082P02AtanP5 = N3.frac (431781467996417371659797384713215748227133826549155287034833263378906916667355533356571197509765625) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_bace9425a78036a5
  have hBridge2 : q11EdgeS004G014082P02AtanP4 = N3.frac (8094894608518327596743027597658245356010692712192295203532210633520660400390625) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_22d70a31a887f3eb
  have hBridge3 : q11EdgeS004G014082P02AtanDown = N3.frac (-7303422075) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-7303422075 : Int) * (-7303422075 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (53339974005597305625 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS004G014082P02AtanDown * q11EdgeS004G014082P02AtanDown) = N3.frac (53339974005597305625) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G014082P02AtanDown ^ 2) = (q11EdgeS004G014082P02AtanDown * q11EdgeS004G014082P02AtanDown) := pow_two q11EdgeS004G014082P02AtanDown
  have hBridge10 : (q11EdgeS004G014082P02AtanDown ^ 2) = N3.frac (53339974005597305625) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (8094894608518327596743027597658245356010692712192295203532210633520660400390625 : Int) * (53339974005597305625 : Int) * (((1 * 2 ^ 370 : Nat) : Int) : Int) = (431781467996417371659797384713215748227133826549155287034833263378906916667355533356571197509765625 : Int) * ((1 * 2 ^ 296 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G014082P02AtanP4 * (q11EdgeS004G014082P02AtanDown ^ 2)) = N3.frac (431781467996417371659797384713215748227133826549155287034833263378906916667355533356571197509765625) (((1 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (431781467996417371659797384713215748227133826549155287034833263378906916667355533356571197509765625 : Int) * ((1 * 2 ^ 370 : Nat) : Int) = (431781467996417371659797384713215748227133826549155287034833263378906916667355533356571197509765625 : Int) * ((1 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G014082P02AtanP4 * (q11EdgeS004G014082P02AtanDown ^ 2)) = q11EdgeS004G014082P02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G014082P02AtanDown ^ 2) 4 q11EdgeS004G014082P02AtanP4 q11EdgeS004G014082P02AtanP5 q11EdgeS004G014082P02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_f86bbbfc2c8a15f0 : q11EdgeS004G014082P02AtanP6 = N3.frac (23031212279027547537069033780110024954641435922042772677371904590084608879504772989009235785051374278128147125244140625) (((1 * 2 ^ 444 : Nat) : Int)) := by simp only [q11EdgeS004G014082P02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G014082P02AtanP6_exact : (q11EdgeS004G014082P02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G014082P02AtanP6 := by
  have hBridge1 : q11EdgeS004G014082P02AtanP6 = N3.frac (23031212279027547537069033780110024954641435922042772677371904590084608879504772989009235785051374278128147125244140625) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_f86bbbfc2c8a15f0
  have hBridge2 : q11EdgeS004G014082P02AtanP5 = N3.frac (431781467996417371659797384713215748227133826549155287034833263378906916667355533356571197509765625) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_bace9425a78036a5
  have hBridge3 : q11EdgeS004G014082P02AtanDown = N3.frac (-7303422075) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-7303422075 : Int) * (-7303422075 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (53339974005597305625 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS004G014082P02AtanDown * q11EdgeS004G014082P02AtanDown) = N3.frac (53339974005597305625) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G014082P02AtanDown ^ 2) = (q11EdgeS004G014082P02AtanDown * q11EdgeS004G014082P02AtanDown) := pow_two q11EdgeS004G014082P02AtanDown
  have hBridge10 : (q11EdgeS004G014082P02AtanDown ^ 2) = N3.frac (53339974005597305625) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (431781467996417371659797384713215748227133826549155287034833263378906916667355533356571197509765625 : Int) * (53339974005597305625 : Int) * (((1 * 2 ^ 444 : Nat) : Int) : Int) = (23031212279027547537069033780110024954641435922042772677371904590084608879504772989009235785051374278128147125244140625 : Int) * ((1 * 2 ^ 370 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G014082P02AtanP5 * (q11EdgeS004G014082P02AtanDown ^ 2)) = N3.frac (23031212279027547537069033780110024954641435922042772677371904590084608879504772989009235785051374278128147125244140625) (((1 * 2 ^ 444 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (23031212279027547537069033780110024954641435922042772677371904590084608879504772989009235785051374278128147125244140625 : Int) * ((1 * 2 ^ 444 : Nat) : Int) = (23031212279027547537069033780110024954641435922042772677371904590084608879504772989009235785051374278128147125244140625 : Int) * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G014082P02AtanP5 * (q11EdgeS004G014082P02AtanDown ^ 2)) = q11EdgeS004G014082P02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G014082P02AtanDown ^ 2) 5 q11EdgeS004G014082P02AtanP5 q11EdgeS004G014082P02AtanP6 q11EdgeS004G014082P02AtanP5_exact hBridge19
def q11EdgeS004G014082P02AtanSeries : QI := ⟨((-331795327150256939048496582178715203695800035278455230006807991885417677981793636886233625152794455396920980963336891928472619784728908388368742575 : Rat) / (1001 * 2 ^ 481)), ((-331795327144572807183577311327695261691779110097649932943820879164367166475291364628674492274841788113393110070216556828105509738307717199558248273 : Rat) / (1001 * 2 ^ 481))⟩
def q11EdgeS004G014082P02AtanShifted : QI := ⟨((1223507861072416074395665970139349084250738216184485903459086743828158066609840803678263676596146295234501011166961516341124036821765431898421681643074223813561989 : Rat) / (477313995361328125 * 2 ^ 481)), ((244701572215025295936793202596514584463677504957444972745716713828599465318439785538311686801913379039634035900332367319531444514404799107025719418568261124252543 : Rat) / (95462799072265625 * 2 ^ 481))⟩
def q11EdgeS004G014082P02AtanPositive : QI := ⟨((691527139327040850710835905089443892918980305771775413815177314698906548791604592322843375524241033524927059514910825049793412988042212646104561607715065802497153 : Rat) / (95462799072265625 * 2 ^ 481)), ((3457635696637914658857380111021090905810119439198747908541809536451315154088820569826010347147808719447494579020590941206007351549408454522632590918337793003221371 : Rat) / (477313995361328125 * 2 ^ 481))⟩
def q11EdgeS004G014082P02AtanValue : QI := ⟨((637847681421 : Rat) / 549755813888), ((318923840711 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_66bb07a607583a0f : q11EdgeS004G014082P02AtanSeries.lo = N3.frac (-331795327150256939048496582178715203695800035278455230006807991885417677981793636886233625152794455396920980963336891928472619784728908388368742575) (((1001 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS004G014082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d797d86af6a46735 : q11EdgeS004G014082P02AtanSeries.hi = N3.frac (-331795327144572807183577311327695261691779110097649932943820879164367166475291364628674492274841788113393110070216556828105509738307717199558248273) (((1001 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS004G014082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G014082P02AtanSeries_exact : atser q11EdgeS004G014082P02AtanRatio = q11EdgeS004G014082P02AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G014082P02AtanRatio q11EdgeS004G014082P02AtanDown q11EdgeS004G014082P02AtanUp q11EdgeS004G014082P02AtanH0 q11EdgeS004G014082P02AtanP6 q11EdgeS004G014082P02AtanSeries
    q11EdgeS004G014082P02AtanDown_exact q11EdgeS004G014082P02AtanUp_exact q11EdgeS004G014082P02AtanH0_exact q11EdgeS004G014082P02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G014082P02AtanDown = N3.frac (-7303422075) (137438953472) := rfl
  have hBridge5 : q11EdgeS004G014082P02AtanUp = N3.frac (-58427376599) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G014082P02AtanH0 = N3.frac (185003878842439037331441648241771937944828601579103657629634809210616284572900587383172257517717605472693735668273) (((77 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_544e6da27d90e4d7
  have hBridge7 : q11EdgeS004G014082P02AtanP6 = N3.frac (23031212279027547537069033780110024954641435922042772677371904590084608879504772989009235785051374278128147125244140625) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_f86bbbfc2c8a15f0
  have hInt8 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-7303422075 : Int) * 1 < (0 : Int) * 137438953472 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7303422074 rfl
  have hBridge11 : q11EdgeS004G014082P02AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((77 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt14 : (((77 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt15 : (-7303422075 : Int) * (185003878842439037331441648241771937944828601579103657629634809210616284572900587383172257517717605472693735668273 : Int) * (((77 * 2 ^ 407 : Nat) : Int) : Int) = (-1351161412698494712088200025343342108701791340864205511845517039777228297104204096674726749082483463425412238793879905326475 : Int) * 137438953472 * ((77 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G014082P02AtanDown * q11EdgeS004G014082P02AtanH0) = N3.frac (-1351161412698494712088200025343342108701791340864205511845517039777228297104204096674726749082483463425412238793879905326475) (((77 * 2 ^ 407 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS004G014082P02AtanDown) = N3.frac (7303422075) (137438953472) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-7303422075) (137438953472))
  have hInt18 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (7303422075 : Int) * (23031212279027547537069033780110024954641435922042772677371904590084608879504772989009235785051374278128147125244140625 : Int) * (((1 * 2 ^ 481 : Nat) : Int) : Int) = (168206664172660850215341862108576252182529136822745165066124820968017758608316174115793785011424161911968299393355846405029296875 : Int) * 137438953472 * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS004G014082P02AtanDown) * q11EdgeS004G014082P02AtanP6) = N3.frac (168206664172660850215341862108576252182529136822745165066124820968017758608316174115793785011424161911968299393355846405029296875) (((1 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (168206664172660850215341862108576252182529136822745165066124820968017758608316174115793785011424161911968299393355846405029296875 : Int) * 1 * (((13 * 2 ^ 481 : Nat) : Int) : Int) = (168206664172660850215341862108576252182529136822745165066124820968017758608316174115793785011424161911968299393355846405029296875 : Int) * ((1 * 2 ^ 481 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS004G014082P02AtanDown) * q11EdgeS004G014082P02AtanP6) / (13 : Rat)) = N3.frac (168206664172660850215341862108576252182529136822745165066124820968017758608316174115793785011424161911968299393355846405029296875) (((13 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((77 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((1001 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt33 : ((-1351161412698494712088200025343342108701791340864205511845517039777228297104204096674726749082483463425412238793879905326475 : Int) * ((13 * 2 ^ 481 : Nat) : Int) - (168206664172660850215341862108576252182529136822745165066124820968017758608316174115793785011424161911968299393355846405029296875 : Int) * ((77 * 2 ^ 407 : Nat) : Int)) * (((1001 * 2 ^ 481 : Nat) : Int) : Int) = (-331795327150256939048496582178715203695800035278455230006807991885417677981793636886233625152794455396920980963336891928472619784728908388368742575 : Int) * ((77 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS004G014082P02AtanDown * q11EdgeS004G014082P02AtanH0) - (((-q11EdgeS004G014082P02AtanDown) * q11EdgeS004G014082P02AtanP6) / (13 : Rat))) = N3.frac (-331795327150256939048496582178715203695800035278455230006807991885417677981793636886233625152794455396920980963336891928472619784728908388368742575) (((1001 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((77 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt36 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((1001 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt38 : ((-1351161412698494712088200025343342108701791340864205511845517039777228297104204096674726749082483463425412238793879905326475 : Int) * ((13 * 2 ^ 481 : Nat) : Int) + (168206664172660850215341862108576252182529136822745165066124820968017758608316174115793785011424161911968299393355846405029296875 : Int) * ((77 * 2 ^ 407 : Nat) : Int)) * (((1001 * 2 ^ 481 : Nat) : Int) : Int) = (-331795327150256913144670299588944270533153270557712393897320921182662257798571207811498799472103641564678089204015957485354513207928562013857023825 : Int) * ((77 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS004G014082P02AtanDown * q11EdgeS004G014082P02AtanH0) + (((-q11EdgeS004G014082P02AtanDown) * q11EdgeS004G014082P02AtanP6) / (13 : Rat))) = N3.frac (-331795327150256913144670299588944270533153270557712393897320921182662257798571207811498799472103641564678089204015957485354513207928562013857023825) (((1001 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-58427376599 : Int) * 137438953472 - (-7303422075 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge44 : (q11EdgeS004G014082P02AtanUp - q11EdgeS004G014082P02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((1001 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((1001 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt48 : ((-331795327150256913144670299588944270533153270557712393897320921182662257798571207811498799472103641564678089204015957485354513207928562013857023825 : Int) * 1099511627776 + (1 : Int) * ((1001 * 2 ^ 481 : Nat) : Int)) * (((1001 * 2 ^ 481 : Nat) : Int) : Int) = (-331795327144572807183577311327695261691779110097649932943820879164367166475291364628674492274841788113393110070216556828105509738307717199558248273 : Int) * ((1001 * 2 ^ 481 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS004G014082P02AtanDown * q11EdgeS004G014082P02AtanH0) + (((-q11EdgeS004G014082P02AtanDown) * q11EdgeS004G014082P02AtanP6) / (13 : Rat))) + (q11EdgeS004G014082P02AtanUp - q11EdgeS004G014082P02AtanDown)) = N3.frac (-331795327144572807183577311327695261691779110097649932943820879164367166475291364628674492274841788113393110070216556828105509738307717199558248273) (((1001 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS004G014082P02AtanSeries.lo = N3.frac (-331795327150256939048496582178715203695800035278455230006807991885417677981793636886233625152794455396920980963336891928472619784728908388368742575) (((1001 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_66bb07a607583a0f
  have hBridge53 : q11EdgeS004G014082P02AtanSeries.hi = N3.frac (-331795327144572807183577311327695261691779110097649932943820879164367166475291364628674492274841788113393110070216556828105509738307717199558248273) (((1001 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_d797d86af6a46735
  have hInt54 : (((1001 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt55 : (((1001 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt56 : (-331795327150256939048496582178715203695800035278455230006807991885417677981793636886233625152794455396920980963336891928472619784728908388368742575 : Int) * ((1001 * 2 ^ 481 : Nat) : Int) = (-331795327150256939048496582178715203695800035278455230006807991885417677981793636886233625152794455396920980963336891928472619784728908388368742575 : Int) * ((1001 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS004G014082P02AtanDown * q11EdgeS004G014082P02AtanH0) - (((-q11EdgeS004G014082P02AtanDown) * q11EdgeS004G014082P02AtanP6) / (13 : Rat))) = q11EdgeS004G014082P02AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((1001 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt59 : (((1001 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt60 : (-331795327144572807183577311327695261691779110097649932943820879164367166475291364628674492274841788113393110070216556828105509738307717199558248273 : Int) * ((1001 * 2 ^ 481 : Nat) : Int) = (-331795327144572807183577311327695261691779110097649932943820879164367166475291364628674492274841788113393110070216556828105509738307717199558248273 : Int) * ((1001 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS004G014082P02AtanDown * q11EdgeS004G014082P02AtanH0) + (((-q11EdgeS004G014082P02AtanDown) * q11EdgeS004G014082P02AtanP6) / (13 : Rat))) + (q11EdgeS004G014082P02AtanUp - q11EdgeS004G014082P02AtanDown)) = q11EdgeS004G014082P02AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_3b9635285e891b1a : q11EdgeS004G014082P02AtanShifted.lo = N3.frac (1223507861072416074395665970139349084250738216184485903459086743828158066609840803678263676596146295234501011166961516341124036821765431898421681643074223813561989) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS004G014082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d84b6146498eed89 : q11EdgeS004G014082P02AtanShifted.hi = N3.frac (244701572215025295936793202596514584463677504957444972745716713828599465318439785538311686801913379039634035900332367319531444514404799107025719418568261124252543) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS004G014082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G014082P02AtanShifted_exact : atanS q11EdgeS004G014082P02AtanReduced = q11EdgeS004G014082P02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G014082P02AtanReduced q11EdgeS004G014082P02AtanRatio q11EdgeS004G014082P02AtanIndex q11EdgeS004G014082P02AtanSeries q11EdgeS004G014082P02AtanShifted
    q11EdgeS004G014082P02AtanIndex_exact q11EdgeS004G014082P02AtanRatio_exact q11EdgeS004G014082P02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G014082P02AtanSeries.lo = N3.frac (-331795327150256939048496582178715203695800035278455230006807991885417677981793636886233625152794455396920980963336891928472619784728908388368742575) (((1001 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_66bb07a607583a0f
  have hBridge9 : q11EdgeS004G014082P02AtanSeries.hi = N3.frac (-331795327144572807183577311327695261691779110097649932943820879164367166475291364628674492274841788113393110070216556828105509738307717199558248273) (((1001 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_d797d86af6a46735
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((1001 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt12 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((463647609000806116214 : Int) * ((1001 * 2 ^ 481 : Nat) : Int) + (-331795327150256939048496582178715203695800035278455230006807991885417677981793636886233625152794455396920980963336891928472619784728908388368742575 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) = (1223507861072416074395665970139349084250738216184485903459086743828158066609840803678263676596146295234501011166961516341124036821765431898421681643074223813561989 : Int) * 1000000000000000000000 * ((1001 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS004G014082P02AtanSeries.lo) = N3.frac (1223507861072416074395665970139349084250738216184485903459086743828158066609840803678263676596146295234501011166961516341124036821765431898421681643074223813561989) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((1001 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt17 : (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt18 : ((463647609000806116215 : Int) * ((1001 * 2 ^ 481 : Nat) : Int) + (-331795327144572807183577311327695261691779110097649932943820879164367166475291364628674492274841788113393110070216556828105509738307717199558248273 : Int) * 1000000000000000000000) * (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) = (244701572215025295936793202596514584463677504957444972745716713828599465318439785538311686801913379039634035900332367319531444514404799107025719418568261124252543 : Int) * 1000000000000000000000 * ((1001 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS004G014082P02AtanSeries.hi) = N3.frac (244701572215025295936793202596514584463677504957444972745716713828599465318439785538311686801913379039634035900332367319531444514404799107025719418568261124252543) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G014082P02AtanShifted.lo = N3.frac (1223507861072416074395665970139349084250738216184485903459086743828158066609840803678263676596146295234501011166961516341124036821765431898421681643074223813561989) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_3b9635285e891b1a
  have hBridge21 : q11EdgeS004G014082P02AtanShifted.hi = N3.frac (244701572215025295936793202596514584463677504957444972745716713828599465318439785538311686801913379039634035900332367319531444514404799107025719418568261124252543) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_d84b6146498eed89
  have hInt22 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (1223507861072416074395665970139349084250738216184485903459086743828158066609840803678263676596146295234501011166961516341124036821765431898421681643074223813561989 : Int) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) = (1223507861072416074395665970139349084250738216184485903459086743828158066609840803678263676596146295234501011166961516341124036821765431898421681643074223813561989 : Int) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS004G014082P02AtanSeries.lo) = q11EdgeS004G014082P02AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt27 : (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt28 : (244701572215025295936793202596514584463677504957444972745716713828599465318439785538311686801913379039634035900332367319531444514404799107025719418568261124252543 : Int) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) = (244701572215025295936793202596514584463677504957444972745716713828599465318439785538311686801913379039634035900332367319531444514404799107025719418568261124252543 : Int) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS004G014082P02AtanSeries.hi) = q11EdgeS004G014082P02AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G014082P02AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_357ff3d5f229a6bf : q11EdgeS004G014082P02AtanPositive.lo = N3.frac (691527139327040850710835905089443892918980305771775413815177314698906548791604592322843375524241033524927059514910825049793412988042212646104561607715065802497153) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS004G014082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_889659c099e5c481 : q11EdgeS004G014082P02AtanPositive.hi = N3.frac (3457635696637914658857380111021090905810119439198747908541809536451315154088820569826010347147808719447494579020590941206007351549408454522632590918337793003221371) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS004G014082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G014082P02AtanPositive_exact : atanP q11EdgeS004G014082P02AtanMagnitude = q11EdgeS004G014082P02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G014082P02AtanMagnitude q11EdgeS004G014082P02AtanReduced q11EdgeS004G014082P02AtanShifted q11EdgeS004G014082P02AtanPositive
    q11EdgeS004G014082P02AtanReduced_exact q11EdgeS004G014082P02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G014082P02AtanMagnitude = N3.frac (9139517910401486274541) (3978386050650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (3978386050650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3978386050649999999999 rfl
  have hInt7 : (1 : Int) * 3978386050650000000000 < (9139517910401486274541 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5161131859751486274540 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G014082P02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G014082P02AtanShifted.lo = N3.frac (1223507861072416074395665970139349084250738216184485903459086743828158066609840803678263676596146295234501011166961516341124036821765431898421681643074223813561989) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_3b9635285e891b1a
  have hBridge24 : q11EdgeS004G014082P02AtanShifted.hi = N3.frac (244701572215025295936793202596514584463677504957444972745716713828599465318439785538311686801913379039634035900332367319531444514404799107025719418568261124252543) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_d84b6146498eed89
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt32 : (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) - (244701572215025295936793202596514584463677504957444972745716713828599465318439785538311686801913379039634035900332367319531444514404799107025719418568261124252543 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) = (691527139327040850710835905089443892918980305771775413815177314698906548791604592322843375524241033524927059514910825049793412988042212646104561607715065802497153 : Int) * 100000000000000000000 * ((95462799072265625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G014082P02AtanShifted.hi) = N3.frac (691527139327040850710835905089443892918980305771775413815177314698906548791604592322843375524241033524927059514910825049793412988042212646104561607715065802497153) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) - (1223507861072416074395665970139349084250738216184485903459086743828158066609840803678263676596146295234501011166961516341124036821765431898421681643074223813561989 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) = (3457635696637914658857380111021090905810119439198747908541809536451315154088820569826010347147808719447494579020590941206007351549408454522632590918337793003221371 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G014082P02AtanShifted.lo) = N3.frac (3457635696637914658857380111021090905810119439198747908541809536451315154088820569826010347147808719447494579020590941206007351549408454522632590918337793003221371) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G014082P02AtanPositive.lo = N3.frac (691527139327040850710835905089443892918980305771775413815177314698906548791604592322843375524241033524927059514910825049793412988042212646104561607715065802497153) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_357ff3d5f229a6bf
  have hBridge46 : q11EdgeS004G014082P02AtanPositive.hi = N3.frac (3457635696637914658857380111021090905810119439198747908541809536451315154088820569826010347147808719447494579020590941206007351549408454522632590918337793003221371) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_889659c099e5c481
  have hInt47 : (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (691527139327040850710835905089443892918980305771775413815177314698906548791604592322843375524241033524927059514910825049793412988042212646104561607715065802497153 : Int) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) = (691527139327040850710835905089443892918980305771775413815177314698906548791604592322843375524241033524927059514910825049793412988042212646104561607715065802497153 : Int) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G014082P02AtanShifted.hi) = q11EdgeS004G014082P02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (3457635696637914658857380111021090905810119439198747908541809536451315154088820569826010347147808719447494579020590941206007351549408454522632590918337793003221371 : Int) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) = (3457635696637914658857380111021090905810119439198747908541809536451315154088820569826010347147808719447494579020590941206007351549408454522632590918337793003221371 : Int) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G014082P02AtanShifted.lo) = q11EdgeS004G014082P02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G014082P02AtanValue_exact : atanI q11EdgeS004G014082P02AtanArgument = q11EdgeS004G014082P02AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G014082P02AtanArgument q11EdgeS004G014082P02AtanMagnitude q11EdgeS004G014082P02AtanPositive q11EdgeS004G014082P02AtanValue
    q11EdgeS004G014082P02AtanMagnitude_exact q11EdgeS004G014082P02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G014082P02AtanArgument = N3.frac (9139517910401486274541) (3978386050650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (3978386050650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3978386050649999999999 rfl
  have hInt7 : (0 : Int) * 3978386050650000000000 ≤ (9139517910401486274541 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9139517910401486274541 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G014082P02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G014082P02AtanPositive.lo = N3.frac (691527139327040850710835905089443892918980305771775413815177314698906548791604592322843375524241033524927059514910825049793412988042212646104561607715065802497153) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_357ff3d5f229a6bf
  have hBridge10 : q11EdgeS004G014082P02AtanPositive.hi = N3.frac (3457635696637914658857380111021090905810119439198747908541809536451315154088820569826010347147808719447494579020590941206007351549408454522632590918337793003221371) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_889659c099e5c481
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1275695362842 : Int) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) ≤ (691527139327040850710835905089443892918980305771775413815177314698906548791604592322843375524241033524927059514910825049793412988042212646104561607715065802497153 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 106648139313046161038932142364154133558944939421849511337746753298477366320399218339399069357978533250525996330907455197588915073426825120509160502596420635721728 rfl
  have hInt13 : (691527139327040850710835905089443892918980305771775413815177314698906548791604592322843375524241033524927059514910825049793412988042212646104561607715065802497153 : Int) * 1099511627776 < ((1275695362842 : Int)+1) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 489373569912857964863811927121121034298100566255876494599832614641471118206918856028205455095481294769758038026645651018525782126388462200886039497403579364278271 rfl
  have hBridge14 : (rdn q11EdgeS004G014082P02AtanPositive.lo) = N3.frac (1275695362842) 1099511627776 := root129_rdn_cert (1275695362842 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((1275695362844 : Int)-1) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) < (3457635696637914658857380111021090905810119439198747908541809536451315154088820569826010347147808719447494579020590941206007351549408454522632590918337793003221371 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 533254297290488842644711789097734968850105263493157009829614629150355683121947959381496125897774075472864426816268561795570361848492968417133473191273239880400895 rfl
  have hInt17 : (3457635696637914658857380111021090905810119439198747908541809536451315154088820569826010347147808719447494579020590941206007351549408454522632590918337793003221371 : Int) * 1099511627776 ≤ (1275695362844 : Int) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2446854248839031786869008558328640870435122264895473019858282210549386739514642412456526496369525064628555744971496969285003124150583468189842526808726760119599104 rfl
  have hBridge18 : (rup q11EdgeS004G014082P02AtanPositive.hi) = N3.frac (1275695362844) 1099511627776 := root129_rup_cert (1275695362844 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G014082P02AtanValue.lo = N3.frac (637847681421) (549755813888) := rfl
  have hBridge20 : q11EdgeS004G014082P02AtanValue.hi = N3.frac (318923840711) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1275695362842 : Int) * 549755813888 = (637847681421 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G014082P02AtanPositive.lo) = q11EdgeS004G014082P02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1275695362844 : Int) * 274877906944 = (318923840711 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G014082P02AtanPositive.hi) = q11EdgeS004G014082P02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G014082P02 : EV := ⟨⟨((145252413683 : Rat) / 1099511627776), ((72626206845 : Rat) / 549755813888)⟩, ⟨((633265215331 : Rat) / 1099511627776), ((316632607667 : Rat) / 549755813888)⟩, ⟨((637847681421 : Rat) / 549755813888), ((318923840711 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS004G014082P02AtU_exact : edge q11EdgeS004G014082P02U q11EdgeS004G014082Y = q11EdgeS004G014082P02 := by
  refine q11Edge082_exact q11EdgeS004G014082P02U q11EdgeS004G014082Y q11EdgeS004G014082P02LogArgument q11EdgeS004G014082P02AtanArgument q11EdgeS004G014082P02LogValue q11EdgeS004G014082P02AtanValue q11EdgeS004G014082P02
    q11EdgeS004G014082P02LogArgument_exact q11EdgeS004G014082P02AtanArgument_exact q11EdgeS004G014082P02LogValue_exact q11EdgeS004G014082P02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G014082P02U = N3.frac (9139517910401486274541) (5603632866192731045000) := rfl
  have hBridge5 : q11EdgeS004G014082Y = N3.frac (795677210130000000) (1120726573238546209) := rfl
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
  have hInt17 : 0 < (5603632866192731045000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5603632866192731044999 rfl
  have hInt18 : (0 : Int) * 5603632866192731045000 ≤ (9139517910401486274541 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9139517910401486274541 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G014082P02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1120726573238546209 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1120726573238546208 rfl
  have hInt22 : (0 : Int) * 1120726573238546209 ≤ (795677210130000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 795677210130000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G014082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G014082P02LogValue.lo = N3.frac (633265215331) (549755813888) := rfl
  have hBridge25 : q11EdgeS004G014082P02LogValue.hi = N3.frac (316632607667) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (633265215331 : Int) * (1099511627776 : Int) = (633265215331 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G014082P02LogValue.lo) = N3.frac (633265215331) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (316632607667 : Int) * (549755813888 : Int) = (316632607667 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G014082P02LogValue.hi) = N3.frac (316632607667) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G014082P02AtanValue.lo = N3.frac (637847681421) (549755813888) := rfl
  have hBridge37 : q11EdgeS004G014082P02AtanValue.hi = N3.frac (318923840711) (274877906944) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((633265215331 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-466246412445 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G014082P02LogValue.lo) - (1 : Rat)) = N3.frac (-466246412445) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5603632866192731045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1232251898833332422205383901184000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (9139517910401486274541 : Int) * (-466246412445 : Int) * (1232251898833332422205383901184000 : Int) = (-852253487440303185020129917812549 : Int) * 5603632866192731045000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS004G014082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G014082P02LogValue.lo) - (1 : Rat))) = N3.frac (-852253487440303185020129917812549) (1232251898833332422205383901184000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1120726573238546209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4813483979817704774239780864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (795677210130000000 : Int) * (637847681421 : Int) * (4813483979817704774239780864 : Int) = (3965006747194924328083828125 : Int) * 1120726573238546209 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS004G014082Y * q11EdgeS004G014082P02AtanValue.lo) = N3.frac (3965006747194924328083828125) (4813483979817704774239780864) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1232251898833332422205383901184000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4813483979817704774239780864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (1232251898833332422205383901184000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-852253487440303185020129917812549 : Int) * 4813483979817704774239780864 + (3965006747194924328083828125 : Int) * 1232251898833332422205383901184000) * (1232251898833332422205383901184000 : Int) = (162788239841597442969330082187451 : Int) * 1232251898833332422205383901184000 * 4813483979817704774239780864 := rfl
  have hBridge57 : ((q11EdgeS004G014082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G014082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS004G014082Y * q11EdgeS004G014082P02AtanValue.lo)) = N3.frac (162788239841597442969330082187451) (1232251898833332422205383901184000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((316632607667 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-233123206221 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G014082P02LogValue.hi) - (1 : Rat)) = N3.frac (-233123206221) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5603632866192731045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (3080629747083331055513459752960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (9139517910401486274541 : Int) * (-233123206221 : Int) * (3080629747083331055513459752960000 : Int) = (-2130633718587048685684722565119561 : Int) * 5603632866192731045000 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS004G014082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G014082P02LogValue.hi) - (1 : Rat))) = N3.frac (-2130633718587048685684722565119561) (3080629747083331055513459752960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1120726573238546209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2406741989908852387119890432 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (795677210130000000 : Int) * (318923840711 : Int) * (2406741989908852387119890432 : Int) = (1982503373600570278143984375 : Int) * 1120726573238546209 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS004G014082Y * q11EdgeS004G014082P02AtanValue.hi) = N3.frac (1982503373600570278143984375) (2406741989908852387119890432) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (3080629747083331055513459752960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2406741989908852387119890432 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (3080629747083331055513459752960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-2130633718587048685684722565119561 : Int) * 2406741989908852387119890432 + (1982503373600570278143984375 : Int) * 3080629747083331055513459752960000) * (3080629747083331055513459752960000 : Int) = (406970599621681270339577434880439 : Int) * 3080629747083331055513459752960000 * 2406741989908852387119890432 := rfl
  have hBridge77 : ((q11EdgeS004G014082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G014082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS004G014082Y * q11EdgeS004G014082P02AtanValue.hi)) = N3.frac (406970599621681270339577434880439) (3080629747083331055513459752960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1232251898833332422205383901184000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (145252413683 : Int) * 1232251898833332422205383901184000 ≤ (162788239841597442969330082187451 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23234855694607905561350269566976 rfl
  have hInt80 : (162788239841597442969330082187451 : Int) * 1099511627776 < ((145252413683 : Int)+1) * 1232251898833332422205383901184000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1209017043138724516644033631617023 rfl
  have hBridge81 : (rdn ((q11EdgeS004G014082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G014082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS004G014082Y * q11EdgeS004G014082P02AtanValue.lo))) = N3.frac (145252413683) 1099511627776 := root129_rdn_cert (145252413683 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (3080629747083331055513459752960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((145252413690 : Int)-1) * 3080629747083331055513459752960000 < (406970599621681270339577434880439 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1022099701338213356792462562033663 rfl
  have hInt84 : (406970599621681270339577434880439 : Int) * 1099511627776 ≤ (145252413690 : Int) * 3080629747083331055513459752960000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2058530045745117698720997190926336 rfl
  have hBridge85 : (rup ((q11EdgeS004G014082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G014082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS004G014082Y * q11EdgeS004G014082P02AtanValue.hi))) = N3.frac (145252413690) 1099511627776 := root129_rup_cert (145252413690 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G014082P02.g.lo = N3.frac (145252413683) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (145252413683 : Int) * 1099511627776 = (145252413683 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G014082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G014082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS004G014082Y * q11EdgeS004G014082P02AtanValue.lo))) = q11EdgeS004G014082P02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G014082P02.g.hi = N3.frac (72626206845) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (145252413690 : Int) * 549755813888 = (72626206845 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G014082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G014082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS004G014082Y * q11EdgeS004G014082P02AtanValue.hi))) = q11EdgeS004G014082P02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G014082P02.l.lo = N3.frac (633265215331) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (633265215331 : Int) * 1099511627776 = (633265215331 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G014082P02LogValue.lo) = q11EdgeS004G014082P02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G014082P02.l.hi = N3.frac (316632607667) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (316632607667 : Int) * 549755813888 = (316632607667 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G014082P02LogValue.hi) = q11EdgeS004G014082P02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G014082P02.a.lo = N3.frac (637847681421) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (637847681421 : Int) * 549755813888 = (637847681421 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS004G014082P02AtanValue.lo = q11EdgeS004G014082P02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G014082P02.a.hi = N3.frac (318923840711) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (318923840711 : Int) * 274877906944 = (318923840711 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS004G014082P02AtanValue.hi = q11EdgeS004G014082P02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G014082P02_exact : edge (q11EdgeS004G014082X - pinnedEdge 2) q11EdgeS004G014082Y = q11EdgeS004G014082P02 := by
  rw [q11EdgeS004G014082P02U_exact]
  exact q11EdgeS004G014082P02AtU_exact

end Li2Lean.P0.Q11Data
end
