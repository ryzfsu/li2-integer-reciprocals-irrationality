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
def q11EdgeS004G014082P06U : Rat := ((6337701477305120752041 : Rat) / 5603632866192731045000)
def q11EdgeS004G014082P06LogArgument : Rat := ((55994015583442014376262791602440065405665681 : Rat) / 31400701299075361992158195195706792025000000)
def q11EdgeS004G014082P06AtanArgument : Rat := ((2112567159101706917347 : Rat) / 1326128683550000000000)
theorem q11EdgeS004G014082P06U_exact : q11EdgeS004G014082X - pinnedEdge 6 = q11EdgeS004G014082P06U := by
  have hBridge1 : q11EdgeS004G014082X = N3.frac (11941334343497851797041) (5603632866192731045000) := rfl
  have hBridge2 : pinnedEdge 6 = N3.frac (32) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5603632866192731045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5603632866192731045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11941334343497851797041 : Int) * 32 - (32 : Int) * 5603632866192731045000) * (5603632866192731045000 : Int) = (6337701477305120752041 : Int) * 5603632866192731045000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G014082X - pinnedEdge 6) = N3.frac (6337701477305120752041) (5603632866192731045000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G014082P06U = N3.frac (6337701477305120752041) (5603632866192731045000) := rfl
  have hInt9 : (5603632866192731045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5603632866192731045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (6337701477305120752041 : Int) * 5603632866192731045000 = (6337701477305120752041 : Int) * 5603632866192731045000 := rfl
  have hBridge12 : (q11EdgeS004G014082X - pinnedEdge 6) = q11EdgeS004G014082P06U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G014082P06LogArgument_exact : q11EdgeS004G014082P06U ^ 2 + q11EdgeS004G014082Y ^ 2 = q11EdgeS004G014082P06LogArgument := by
  have hBridge1 : q11EdgeS004G014082P06U = N3.frac (6337701477305120752041) (5603632866192731045000) := rfl
  have hInt2 : (5603632866192731045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5603632866192731045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (31400701299075361992158195195706792025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (6337701477305120752041 : Int) * (6337701477305120752041 : Int) * (31400701299075361992158195195706792025000000 : Int) = (40166460015435510010840291602440065405665681 : Int) * 5603632866192731045000 * 5603632866192731045000 := rfl
  have hBridge6 : (q11EdgeS004G014082P06U * q11EdgeS004G014082P06U) = N3.frac (40166460015435510010840291602440065405665681) (31400701299075361992158195195706792025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G014082P06U ^ 2) = (q11EdgeS004G014082P06U * q11EdgeS004G014082P06U) := pow_two q11EdgeS004G014082P06U
  have hBridge8 : (q11EdgeS004G014082P06U ^ 2) = N3.frac (40166460015435510010840291602440065405665681) (31400701299075361992158195195706792025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((40166460015435510010840291602440065405665681 : Int) * 1256028051963014479686327807828271681 + (633102222720260174616900000000000000 : Int) * 31400701299075361992158195195706792025000000) * (31400701299075361992158195195706792025000000 : Int) = (55994015583442014376262791602440065405665681 : Int) * 31400701299075361992158195195706792025000000 * 1256028051963014479686327807828271681 := rfl
  have hBridge21 : ((q11EdgeS004G014082P06U ^ 2) + (q11EdgeS004G014082Y ^ 2)) = N3.frac (55994015583442014376262791602440065405665681) (31400701299075361992158195195706792025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G014082P06LogArgument = N3.frac (55994015583442014376262791602440065405665681) (31400701299075361992158195195706792025000000) := rfl
  have hInt23 : (31400701299075361992158195195706792025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (31400701299075361992158195195706792025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (55994015583442014376262791602440065405665681 : Int) * 31400701299075361992158195195706792025000000 = (55994015583442014376262791602440065405665681 : Int) * 31400701299075361992158195195706792025000000 := rfl
  have hBridge26 : ((q11EdgeS004G014082P06U ^ 2) + (q11EdgeS004G014082Y ^ 2)) = q11EdgeS004G014082P06LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G014082P06AtanArgument_exact : q11EdgeS004G014082P06U / q11EdgeS004G014082Y = q11EdgeS004G014082P06AtanArgument := by
  have hBridge1 : q11EdgeS004G014082P06U = N3.frac (6337701477305120752041) (5603632866192731045000) := rfl
  have hBridge2 : q11EdgeS004G014082Y = N3.frac (795677210130000000) (1120726573238546209) := rfl
  have hInt3 : (5603632866192731045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1120726573238546209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1326128683550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (795677210130000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (6337701477305120752041 : Int) * 1120726573238546209 * (1326128683550000000000 : Int) = (2112567159101706917347 : Int) * 5603632866192731045000 * (795677210130000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G014082P06U / q11EdgeS004G014082Y) = N3.frac (2112567159101706917347) (1326128683550000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G014082P06AtanArgument = N3.frac (2112567159101706917347) (1326128683550000000000) := rfl
  have hInt10 : (1326128683550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1326128683550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2112567159101706917347 : Int) * 1326128683550000000000 = (2112567159101706917347 : Int) * 1326128683550000000000 := rfl
  have hBridge13 : (q11EdgeS004G014082P06U / q11EdgeS004G014082Y) = q11EdgeS004G014082P06AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G014082P06LogK : Int := 1
def q11EdgeS004G014082P06LogDown : Rat := ((980329557507 : Rat) / 1099511627776)
def q11EdgeS004G014082P06LogUp : Rat := ((245082389377 : Rat) / 274877906944)
def q11EdgeS004G014082P06LogY : Rat := ((-119182070269 : Rat) / 2079841185283)
theorem q11EdgeS004G014082P06LogK_exact : logRed q11EdgeS004G014082P06LogArgument = q11EdgeS004G014082P06LogK := by
  have hBridge1 : q11EdgeS004G014082P06LogArgument = N3.frac (55994015583442014376262791602440065405665681) (31400701299075361992158195195706792025000000) := rfl
  have hInt2 : (31400701299075361992158195195706792025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-12929393273684755217017890831371851472275279 : Int) * 55994015583442014376262791602440065405665681 + (23055811446875959573551947795373626525761387 : Int) * 31400701299075361992158195195706792025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G014082P06LogArgument.num = (55994015583442014376262791602440065405665681 : Int) ∧ q11EdgeS004G014082P06LogArgument.den = (31400701299075361992158195195706792025000000 : Nat) := N3.canonical hInt2 (-12929393273684755217017890831371851472275279) (23055811446875959573551947795373626525761387) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 145 ≤ 55994015583442014376262791602440065405665681 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (55994015583442014376262791602440065405665681 : Nat) < 2 ^ (145 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 55994015583442014376262791602440065405665681 = 145 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 31400701299075361992158195195706792025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (31400701299075361992158195195706792025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 31400701299075361992158195195706792025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (31400701299075361992158195195706792025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (62801402598150723984316390391413584050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (55994015583442014376262791602440065405665681 : Int) * 1 * (62801402598150723984316390391413584050000000 : Int) = (55994015583442014376262791602440065405665681 : Int) * 31400701299075361992158195195706792025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS004G014082P06LogArgument / pow2z (1 : Int)) = N3.frac (55994015583442014376262791602440065405665681) (62801402598150723984316390391413584050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (62801402598150723984316390391413584050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62801402598150723984316390391413584049999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (55994015583442014376262791602440065405665681 : Int) * 3 ≤ (4 : Int) * 62801402598150723984316390391413584050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 83223563642276852808477186758334139983002957 rfl
  have hBridge42 : (q11EdgeS004G014082P06LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (62801402598150723984316390391413584050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62801402598150723984316390391413584049999999 rfl
  have hInt45 : (2 : Int) * 62801402598150723984316390391413584050000000 ≤ (55994015583442014376262791602440065405665681 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 42379241554024595160155594024493028116997043 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G014082P06LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (145 : Int) - 144 = 1 := rfl
  have he : (Nat.log2 q11EdgeS004G014082P06LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G014082P06LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 55994015583442014376262791602440065405665681 : Int) - (Nat.log2 31400701299075361992158195195706792025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G014082P06LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS004G014082P06LogDown_exact : rdn (q11EdgeS004G014082P06LogArgument / pow2z q11EdgeS004G014082P06LogK) = q11EdgeS004G014082P06LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G014082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G014082P06LogK]
  have hBridge8 : pow2z q11EdgeS004G014082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G014082P06LogArgument = N3.frac (55994015583442014376262791602440065405665681) (31400701299075361992158195195706792025000000) := rfl
  have hInt10 : (31400701299075361992158195195706792025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (62801402598150723984316390391413584050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (55994015583442014376262791602440065405665681 : Int) * 1 * (62801402598150723984316390391413584050000000 : Int) = (55994015583442014376262791602440065405665681 : Int) * 31400701299075361992158195195706792025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G014082P06LogArgument / pow2z q11EdgeS004G014082P06LogK) = N3.frac (55994015583442014376262791602440065405665681) (62801402598150723984316390391413584050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (62801402598150723984316390391413584050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (980329557507 : Int) * 62801402598150723984316390391413584050000000 ≤ (55994015583442014376262791602440065405665681 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 980199716516330038794383697925725819555456 rfl
  have hInt18 : (55994015583442014376262791602440065405665681 : Int) * 1099511627776 < ((980329557507 : Int)+1) * 62801402598150723984316390391413584050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 61821202881634393945522006693487858230444543 rfl
  have hBridge19 : (rdn (q11EdgeS004G014082P06LogArgument / pow2z q11EdgeS004G014082P06LogK)) = N3.frac (980329557507) 1099511627776 := root129_rdn_cert (980329557507 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G014082P06LogDown = N3.frac (980329557507) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (980329557507 : Int) * 1099511627776 = (980329557507 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G014082P06LogArgument / pow2z q11EdgeS004G014082P06LogK)) = q11EdgeS004G014082P06LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G014082P06LogUp_exact : rup (q11EdgeS004G014082P06LogArgument / pow2z q11EdgeS004G014082P06LogK) = q11EdgeS004G014082P06LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G014082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G014082P06LogK]
  have hBridge8 : pow2z q11EdgeS004G014082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G014082P06LogArgument = N3.frac (55994015583442014376262791602440065405665681) (31400701299075361992158195195706792025000000) := rfl
  have hInt10 : (31400701299075361992158195195706792025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (62801402598150723984316390391413584050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (55994015583442014376262791602440065405665681 : Int) * 1 * (62801402598150723984316390391413584050000000 : Int) = (55994015583442014376262791602440065405665681 : Int) * 31400701299075361992158195195706792025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G014082P06LogArgument / pow2z q11EdgeS004G014082P06LogK) = N3.frac (55994015583442014376262791602440065405665681) (62801402598150723984316390391413584050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (62801402598150723984316390391413584050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((980329557508 : Int)-1) * 62801402598150723984316390391413584050000000 < (55994015583442014376262791602440065405665681 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 980199716516330038794383697925725819555455 rfl
  have hInt18 : (55994015583442014376262791602440065405665681 : Int) * 1099511627776 ≤ (980329557508 : Int) * 62801402598150723984316390391413584050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 61821202881634393945522006693487858230444544 rfl
  have hBridge19 : (rup (q11EdgeS004G014082P06LogArgument / pow2z q11EdgeS004G014082P06LogK)) = N3.frac (980329557508) 1099511627776 := root129_rup_cert (980329557508 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G014082P06LogUp = N3.frac (245082389377) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (980329557508 : Int) * 274877906944 = (245082389377 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G014082P06LogArgument / pow2z q11EdgeS004G014082P06LogK)) = q11EdgeS004G014082P06LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G014082P06LogY_exact : logCoordinate q11EdgeS004G014082P06LogDown = q11EdgeS004G014082P06LogY := by
  have hBridge1 : q11EdgeS004G014082P06LogDown = N3.frac (980329557507) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((980329557507 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-119182070269 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G014082P06LogDown - (1 : Rat)) = N3.frac (-119182070269) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((980329557507 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2079841185283 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G014082P06LogDown + (1 : Rat)) = N3.frac (2079841185283) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2079841185283 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2079841185283 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-119182070269 : Int) * 1099511627776 * (2079841185283 : Int) = (-119182070269 : Int) * 1099511627776 * (2079841185283 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G014082P06LogDown - (1 : Rat)) / (q11EdgeS004G014082P06LogDown + (1 : Rat))) = N3.frac (-119182070269) (2079841185283) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G014082P06LogDown = ((q11EdgeS004G014082P06LogDown - (1 : Rat)) / (q11EdgeS004G014082P06LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G014082P06LogDown = N3.frac (-119182070269) (2079841185283) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G014082P06LogY = N3.frac (-119182070269) (2079841185283) := rfl
  have hInt23 : (2079841185283 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2079841185283 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-119182070269 : Int) * 2079841185283 = (-119182070269 : Int) * 2079841185283 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G014082P06LogDown = q11EdgeS004G014082P06LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G014082P06LogH0 : Rat := ((5253890509945975132353818318234004867586230843757623055058531365103262069228172074858380377884709870709580278528964918934634572 : Rat) / 5248134758333198565351072384794341157147183156845839084056181279546386688929329653096791900160836308706493743710186734647740785)
def q11EdgeS004G014082P06LogH1 : Rat := ((405210036406633624019383522639293729263193427608645899257815563723058807985744877512196161819294569667 : Rat) / 1213234161012158167085977994955892634215084883514982336343936017025168993977046530660209815647870465065)
def q11EdgeS004G014082P06LogH2 : Rat := ((56225628774107075971155178659623303568422018352272614830958913229954614788192 : Rat) / 280468623087407311854918208243270930823863552256656604069008085379511915767585)
def q11EdgeS004G014082P06LogH3 : Rat := ((1857234005366243294196077374905266604201373108626335 : Rat) / 12967430536397144007572065190283750694811298345149253)
def q11EdgeS004G014082P06LogH4 : Rat := ((47710972208855781377282228 : Rat) / 428248196243940039243218811)
def q11EdgeS004G014082P06LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G014082P06LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G014082P06LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G014082P06LogP1 : Rat := ((14204365873604853732361 : Rat) / 4325739355999394335790089)
def q11EdgeS004G014082P06LogP2 : Rat := ((201764009871230179557576376269857032218634321 : Rat) / 18712020976042054844981335050914503167115870627921)
def q11EdgeS004G014082P06LogP3 : Rat := ((2865929816336574801462035338778508541917575160756230830631062961881 : Rat) / 80943325566351316552645947544955535591302612483883579817895551336078474969)
def q11EdgeS004G014082P06LogP4 : Rat := ((40708715679317869337694937771724414872956854562630059438732464582650433964591510319131041 : Rat) / 350139729007837854858868108212378826613300110682534584803444737958201729863505492254028806824782241)
def q11EdgeS004G014082P06LogP5 : Rat := ((578241491753585573757685261412967845201965124497863530541818397978989620105040096711831835328624249371101317801 : Rat) / 1514613205868166974127293617545264403217080276145985305643919561196648395073399611283345425731843090535784630219390111009449)
def q11EdgeS004G014082P06LogP6 : Rat := ((8213553712166993373761937535881185806206693780690137286043785244034935905450715796010374624420577916875012387209294444318020459058161 : Rat) / 6551821953740342680551214845043951709554365896363982572169519548076354977473107801379565578670388057219285928605539537071048142968667175488759550961)
theorem q11EdgeS004G014082P06LogH6_exact : hsum (q11EdgeS004G014082P06LogY ^ 2) 6 0 = q11EdgeS004G014082P06LogH6 := by
  have hBridge1 : q11EdgeS004G014082P06LogY = N3.frac (-119182070269) (2079841185283) := rfl
  have hInt2 : (2079841185283 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2079841185283 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4325739355999394335790089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-119182070269 : Int) * (-119182070269 : Int) * (4325739355999394335790089 : Int) = (14204365873604853732361 : Int) * 2079841185283 * 2079841185283 := rfl
  have hBridge6 : (q11EdgeS004G014082P06LogY * q11EdgeS004G014082P06LogY) = N3.frac (14204365873604853732361) (4325739355999394335790089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G014082P06LogY ^ 2) = (q11EdgeS004G014082P06LogY * q11EdgeS004G014082P06LogY) := pow_two q11EdgeS004G014082P06LogY
  have hBridge8 : (q11EdgeS004G014082P06LogY ^ 2) = N3.frac (14204365873604853732361) (4325739355999394335790089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G014082P06LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G014082P06LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G014082P06LogH5_exact : hsum (q11EdgeS004G014082P06LogY ^ 2) 5 1 = q11EdgeS004G014082P06LogH5 := by
  have hBridge1 : q11EdgeS004G014082P06LogY = N3.frac (-119182070269) (2079841185283) := rfl
  have hInt2 : (2079841185283 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2079841185283 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4325739355999394335790089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-119182070269 : Int) * (-119182070269 : Int) * (4325739355999394335790089 : Int) = (14204365873604853732361 : Int) * 2079841185283 * 2079841185283 := rfl
  have hBridge6 : (q11EdgeS004G014082P06LogY * q11EdgeS004G014082P06LogY) = N3.frac (14204365873604853732361) (4325739355999394335790089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G014082P06LogY ^ 2) = (q11EdgeS004G014082P06LogY * q11EdgeS004G014082P06LogY) := pow_two q11EdgeS004G014082P06LogY
  have hBridge8 : (q11EdgeS004G014082P06LogY ^ 2) = N3.frac (14204365873604853732361) (4325739355999394335790089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G014082P06LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G014082P06LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4325739355999394335790089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (14204365873604853732361 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4325739355999394335790089 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G014082P06LogY ^ 2) * q11EdgeS004G014082P06LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G014082P06LogY ^ 2) * q11EdgeS004G014082P06LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G014082P06LogY ^ 2) * q11EdgeS004G014082P06LogH6)) = q11EdgeS004G014082P06LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G014082P06LogY ^ 2) 5 0 q11EdgeS004G014082P06LogH6 q11EdgeS004G014082P06LogH5 q11EdgeS004G014082P06LogH6_exact hBridge32
theorem q11EdgeS004G014082P06LogH4_exact : hsum (q11EdgeS004G014082P06LogY ^ 2) 4 2 = q11EdgeS004G014082P06LogH4 := by
  have hBridge1 : q11EdgeS004G014082P06LogY = N3.frac (-119182070269) (2079841185283) := rfl
  have hInt2 : (2079841185283 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2079841185283 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4325739355999394335790089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-119182070269 : Int) * (-119182070269 : Int) * (4325739355999394335790089 : Int) = (14204365873604853732361 : Int) * 2079841185283 * 2079841185283 := rfl
  have hBridge6 : (q11EdgeS004G014082P06LogY * q11EdgeS004G014082P06LogY) = N3.frac (14204365873604853732361) (4325739355999394335790089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G014082P06LogY ^ 2) = (q11EdgeS004G014082P06LogY * q11EdgeS004G014082P06LogY) := pow_two q11EdgeS004G014082P06LogY
  have hBridge8 : (q11EdgeS004G014082P06LogY ^ 2) = N3.frac (14204365873604853732361) (4325739355999394335790089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G014082P06LogH4 = N3.frac (47710972208855781377282228) (428248196243940039243218811) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G014082P06LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4325739355999394335790089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (47583132915993337693690979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (14204365873604853732361 : Int) * (1 : Int) * (47583132915993337693690979 : Int) = (14204365873604853732361 : Int) * 4325739355999394335790089 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G014082P06LogY ^ 2) * q11EdgeS004G014082P06LogH5) = N3.frac (14204365873604853732361) (47583132915993337693690979) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (47583132915993337693690979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (428248196243940039243218811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 47583132915993337693690979 + (14204365873604853732361 : Int) * 9) * (428248196243940039243218811 : Int) = (47710972208855781377282228 : Int) * 9 * 47583132915993337693690979 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G014082P06LogY ^ 2) * q11EdgeS004G014082P06LogH5)) = N3.frac (47710972208855781377282228) (428248196243940039243218811) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (428248196243940039243218811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (428248196243940039243218811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (47710972208855781377282228 : Int) * 428248196243940039243218811 = (47710972208855781377282228 : Int) * 428248196243940039243218811 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G014082P06LogY ^ 2) * q11EdgeS004G014082P06LogH5)) = q11EdgeS004G014082P06LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G014082P06LogY ^ 2) 4 1 q11EdgeS004G014082P06LogH5 q11EdgeS004G014082P06LogH4 q11EdgeS004G014082P06LogH5_exact hBridge32
theorem q11EdgeS004G014082P06LogH3_exact : hsum (q11EdgeS004G014082P06LogY ^ 2) 3 3 = q11EdgeS004G014082P06LogH3 := by
  have hBridge1 : q11EdgeS004G014082P06LogY = N3.frac (-119182070269) (2079841185283) := rfl
  have hInt2 : (2079841185283 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2079841185283 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4325739355999394335790089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-119182070269 : Int) * (-119182070269 : Int) * (4325739355999394335790089 : Int) = (14204365873604853732361 : Int) * 2079841185283 * 2079841185283 := rfl
  have hBridge6 : (q11EdgeS004G014082P06LogY * q11EdgeS004G014082P06LogY) = N3.frac (14204365873604853732361) (4325739355999394335790089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G014082P06LogY ^ 2) = (q11EdgeS004G014082P06LogY * q11EdgeS004G014082P06LogY) := pow_two q11EdgeS004G014082P06LogY
  have hBridge8 : (q11EdgeS004G014082P06LogY ^ 2) = N3.frac (14204365873604853732361) (4325739355999394335790089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G014082P06LogH3 = N3.frac (1857234005366243294196077374905266604201373108626335) (12967430536397144007572065190283750694811298345149253) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G014082P06LogH4 = N3.frac (47710972208855781377282228) (428248196243940039243218811) := rfl
  have hInt19 : (4325739355999394335790089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (428248196243940039243218811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1852490076628163429653152170040535813544471192164179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (14204365873604853732361 : Int) * (47710972208855781377282228 : Int) * (1852490076628163429653152170040535813544471192164179 : Int) = (677704105439980648989314980675827236700273780308 : Int) * 4325739355999394335790089 * 428248196243940039243218811 := rfl
  have hBridge23 : ((q11EdgeS004G014082P06LogY ^ 2) * q11EdgeS004G014082P06LogH4) = N3.frac (677704105439980648989314980675827236700273780308) (1852490076628163429653152170040535813544471192164179) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1852490076628163429653152170040535813544471192164179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (12967430536397144007572065190283750694811298345149253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1852490076628163429653152170040535813544471192164179 + (677704105439980648989314980675827236700273780308 : Int) * 7) * (12967430536397144007572065190283750694811298345149253 : Int) = (1857234005366243294196077374905266604201373108626335 : Int) * 7 * 1852490076628163429653152170040535813544471192164179 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G014082P06LogY ^ 2) * q11EdgeS004G014082P06LogH4)) = N3.frac (1857234005366243294196077374905266604201373108626335) (12967430536397144007572065190283750694811298345149253) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (12967430536397144007572065190283750694811298345149253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (12967430536397144007572065190283750694811298345149253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1857234005366243294196077374905266604201373108626335 : Int) * 12967430536397144007572065190283750694811298345149253 = (1857234005366243294196077374905266604201373108626335 : Int) * 12967430536397144007572065190283750694811298345149253 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G014082P06LogY ^ 2) * q11EdgeS004G014082P06LogH4)) = q11EdgeS004G014082P06LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G014082P06LogY ^ 2) 3 2 q11EdgeS004G014082P06LogH4 q11EdgeS004G014082P06LogH3 q11EdgeS004G014082P06LogH4_exact hBridge32
theorem q11EdgeS004G014082P06LogH2_exact : hsum (q11EdgeS004G014082P06LogY ^ 2) 2 4 = q11EdgeS004G014082P06LogH2 := by
  have hBridge1 : q11EdgeS004G014082P06LogY = N3.frac (-119182070269) (2079841185283) := rfl
  have hInt2 : (2079841185283 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2079841185283 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4325739355999394335790089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-119182070269 : Int) * (-119182070269 : Int) * (4325739355999394335790089 : Int) = (14204365873604853732361 : Int) * 2079841185283 * 2079841185283 := rfl
  have hBridge6 : (q11EdgeS004G014082P06LogY * q11EdgeS004G014082P06LogY) = N3.frac (14204365873604853732361) (4325739355999394335790089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G014082P06LogY ^ 2) = (q11EdgeS004G014082P06LogY * q11EdgeS004G014082P06LogY) := pow_two q11EdgeS004G014082P06LogY
  have hBridge8 : (q11EdgeS004G014082P06LogY ^ 2) = N3.frac (14204365873604853732361) (4325739355999394335790089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G014082P06LogH2 = N3.frac (56225628774107075971155178659623303568422018352272614830958913229954614788192) (280468623087407311854918208243270930823863552256656604069008085379511915767585) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G014082P06LogH3 = N3.frac (1857234005366243294196077374905266604201373108626335) (12967430536397144007572065190283750694811298345149253) := rfl
  have hInt19 : (4325739355999394335790089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (12967430536397144007572065190283750694811298345149253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (56093724617481462370983641648654186164772710451331320813801617075902383153517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (14204365873604853732361 : Int) * (1857234005366243294196077374905266604201373108626335 : Int) * (56093724617481462370983641648654186164772710451331320813801617075902383153517 : Int) = (26380831325122720034307402193823480729861580188258803431459230810446326935 : Int) * 4325739355999394335790089 * 12967430536397144007572065190283750694811298345149253 := rfl
  have hBridge23 : ((q11EdgeS004G014082P06LogY ^ 2) * q11EdgeS004G014082P06LogH3) = N3.frac (26380831325122720034307402193823480729861580188258803431459230810446326935) (56093724617481462370983641648654186164772710451331320813801617075902383153517) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (56093724617481462370983641648654186164772710451331320813801617075902383153517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (280468623087407311854918208243270930823863552256656604069008085379511915767585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 56093724617481462370983641648654186164772710451331320813801617075902383153517 + (26380831325122720034307402193823480729861580188258803431459230810446326935 : Int) * 5) * (280468623087407311854918208243270930823863552256656604069008085379511915767585 : Int) = (56225628774107075971155178659623303568422018352272614830958913229954614788192 : Int) * 5 * 56093724617481462370983641648654186164772710451331320813801617075902383153517 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G014082P06LogY ^ 2) * q11EdgeS004G014082P06LogH3)) = N3.frac (56225628774107075971155178659623303568422018352272614830958913229954614788192) (280468623087407311854918208243270930823863552256656604069008085379511915767585) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (280468623087407311854918208243270930823863552256656604069008085379511915767585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (280468623087407311854918208243270930823863552256656604069008085379511915767585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (56225628774107075971155178659623303568422018352272614830958913229954614788192 : Int) * 280468623087407311854918208243270930823863552256656604069008085379511915767585 = (56225628774107075971155178659623303568422018352272614830958913229954614788192 : Int) * 280468623087407311854918208243270930823863552256656604069008085379511915767585 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G014082P06LogY ^ 2) * q11EdgeS004G014082P06LogH3)) = q11EdgeS004G014082P06LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G014082P06LogY ^ 2) 2 3 q11EdgeS004G014082P06LogH3 q11EdgeS004G014082P06LogH2 q11EdgeS004G014082P06LogH3_exact hBridge32
theorem q11EdgeS004G014082P06LogH1_exact : hsum (q11EdgeS004G014082P06LogY ^ 2) 1 5 = q11EdgeS004G014082P06LogH1 := by
  have hBridge1 : q11EdgeS004G014082P06LogY = N3.frac (-119182070269) (2079841185283) := rfl
  have hInt2 : (2079841185283 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2079841185283 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4325739355999394335790089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-119182070269 : Int) * (-119182070269 : Int) * (4325739355999394335790089 : Int) = (14204365873604853732361 : Int) * 2079841185283 * 2079841185283 := rfl
  have hBridge6 : (q11EdgeS004G014082P06LogY * q11EdgeS004G014082P06LogY) = N3.frac (14204365873604853732361) (4325739355999394335790089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G014082P06LogY ^ 2) = (q11EdgeS004G014082P06LogY * q11EdgeS004G014082P06LogY) := pow_two q11EdgeS004G014082P06LogY
  have hBridge8 : (q11EdgeS004G014082P06LogY ^ 2) = N3.frac (14204365873604853732361) (4325739355999394335790089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G014082P06LogH1 = N3.frac (405210036406633624019383522639293729263193427608645899257815563723058807985744877512196161819294569667) (1213234161012158167085977994955892634215084883514982336343936017025168993977046530660209815647870465065) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G014082P06LogH2 = N3.frac (56225628774107075971155178659623303568422018352272614830958913229954614788192) (280468623087407311854918208243270930823863552256656604069008085379511915767585) := rfl
  have hInt19 : (4325739355999394335790089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (280468623087407311854918208243270930823863552256656604069008085379511915767585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1213234161012158167085977994955892634215084883514982336343936017025168993977046530660209815647870465065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (14204365873604853732361 : Int) * (56225628774107075971155178659623303568422018352272614830958913229954614788192 : Int) * (1213234161012158167085977994955892634215084883514982336343936017025168993977046530660209815647870465065 : Int) = (798649402580901657390857653996184524831799770318453809836891381335809993396033958792889936671081312 : Int) * 4325739355999394335790089 * 280468623087407311854918208243270930823863552256656604069008085379511915767585 := rfl
  have hBridge23 : ((q11EdgeS004G014082P06LogY ^ 2) * q11EdgeS004G014082P06LogH2) = N3.frac (798649402580901657390857653996184524831799770318453809836891381335809993396033958792889936671081312) (1213234161012158167085977994955892634215084883514982336343936017025168993977046530660209815647870465065) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1213234161012158167085977994955892634215084883514982336343936017025168993977046530660209815647870465065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1213234161012158167085977994955892634215084883514982336343936017025168993977046530660209815647870465065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1213234161012158167085977994955892634215084883514982336343936017025168993977046530660209815647870465065 + (798649402580901657390857653996184524831799770318453809836891381335809993396033958792889936671081312 : Int) * 3) * (1213234161012158167085977994955892634215084883514982336343936017025168993977046530660209815647870465065 : Int) = (405210036406633624019383522639293729263193427608645899257815563723058807985744877512196161819294569667 : Int) * 3 * 1213234161012158167085977994955892634215084883514982336343936017025168993977046530660209815647870465065 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G014082P06LogY ^ 2) * q11EdgeS004G014082P06LogH2)) = N3.frac (405210036406633624019383522639293729263193427608645899257815563723058807985744877512196161819294569667) (1213234161012158167085977994955892634215084883514982336343936017025168993977046530660209815647870465065) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1213234161012158167085977994955892634215084883514982336343936017025168993977046530660209815647870465065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1213234161012158167085977994955892634215084883514982336343936017025168993977046530660209815647870465065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (405210036406633624019383522639293729263193427608645899257815563723058807985744877512196161819294569667 : Int) * 1213234161012158167085977994955892634215084883514982336343936017025168993977046530660209815647870465065 = (405210036406633624019383522639293729263193427608645899257815563723058807985744877512196161819294569667 : Int) * 1213234161012158167085977994955892634215084883514982336343936017025168993977046530660209815647870465065 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G014082P06LogY ^ 2) * q11EdgeS004G014082P06LogH2)) = q11EdgeS004G014082P06LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G014082P06LogY ^ 2) 1 4 q11EdgeS004G014082P06LogH2 q11EdgeS004G014082P06LogH1 q11EdgeS004G014082P06LogH2_exact hBridge32
theorem q11EdgeS004G014082P06LogH0_exact : hsum (q11EdgeS004G014082P06LogY ^ 2) 0 6 = q11EdgeS004G014082P06LogH0 := by
  have hBridge1 : q11EdgeS004G014082P06LogY = N3.frac (-119182070269) (2079841185283) := rfl
  have hInt2 : (2079841185283 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2079841185283 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4325739355999394335790089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-119182070269 : Int) * (-119182070269 : Int) * (4325739355999394335790089 : Int) = (14204365873604853732361 : Int) * 2079841185283 * 2079841185283 := rfl
  have hBridge6 : (q11EdgeS004G014082P06LogY * q11EdgeS004G014082P06LogY) = N3.frac (14204365873604853732361) (4325739355999394335790089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G014082P06LogY ^ 2) = (q11EdgeS004G014082P06LogY * q11EdgeS004G014082P06LogY) := pow_two q11EdgeS004G014082P06LogY
  have hBridge8 : (q11EdgeS004G014082P06LogY ^ 2) = N3.frac (14204365873604853732361) (4325739355999394335790089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G014082P06LogH0 = N3.frac (5253890509945975132353818318234004867586230843757623055058531365103262069228172074858380377884709870709580278528964918934634572) (5248134758333198565351072384794341157147183156845839084056181279546386688929329653096791900160836308706493743710186734647740785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G014082P06LogH1 = N3.frac (405210036406633624019383522639293729263193427608645899257815563723058807985744877512196161819294569667) (1213234161012158167085977994955892634215084883514982336343936017025168993977046530660209815647870465065) := rfl
  have hInt19 : (4325739355999394335790089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1213234161012158167085977994955892634215084883514982336343936017025168993977046530660209815647870465065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5248134758333198565351072384794341157147183156845839084056181279546386688929329653096791900160836308706493743710186734647740785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (14204365873604853732361 : Int) * (405210036406633624019383522639293729263193427608645899257815563723058807985744877512196161819294569667 : Int) * (5248134758333198565351072384794341157147183156845839084056181279546386688929329653096791900160836308706493743710186734647740785 : Int) = (5755751612776567002745933439663710439047686911783971002350085556875380298842421761588477723873562003086534818778184286893787 : Int) * 4325739355999394335790089 * 1213234161012158167085977994955892634215084883514982336343936017025168993977046530660209815647870465065 := rfl
  have hBridge23 : ((q11EdgeS004G014082P06LogY ^ 2) * q11EdgeS004G014082P06LogH1) = N3.frac (5755751612776567002745933439663710439047686911783971002350085556875380298842421761588477723873562003086534818778184286893787) (5248134758333198565351072384794341157147183156845839084056181279546386688929329653096791900160836308706493743710186734647740785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5248134758333198565351072384794341157147183156845839084056181279546386688929329653096791900160836308706493743710186734647740785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5248134758333198565351072384794341157147183156845839084056181279546386688929329653096791900160836308706493743710186734647740785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 5248134758333198565351072384794341157147183156845839084056181279546386688929329653096791900160836308706493743710186734647740785 + (5755751612776567002745933439663710439047686911783971002350085556875380298842421761588477723873562003086534818778184286893787 : Int) * 1) * (5248134758333198565351072384794341157147183156845839084056181279546386688929329653096791900160836308706493743710186734647740785 : Int) = (5253890509945975132353818318234004867586230843757623055058531365103262069228172074858380377884709870709580278528964918934634572 : Int) * 1 * 5248134758333198565351072384794341157147183156845839084056181279546386688929329653096791900160836308706493743710186734647740785 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G014082P06LogY ^ 2) * q11EdgeS004G014082P06LogH1)) = N3.frac (5253890509945975132353818318234004867586230843757623055058531365103262069228172074858380377884709870709580278528964918934634572) (5248134758333198565351072384794341157147183156845839084056181279546386688929329653096791900160836308706493743710186734647740785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5248134758333198565351072384794341157147183156845839084056181279546386688929329653096791900160836308706493743710186734647740785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5248134758333198565351072384794341157147183156845839084056181279546386688929329653096791900160836308706493743710186734647740785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5253890509945975132353818318234004867586230843757623055058531365103262069228172074858380377884709870709580278528964918934634572 : Int) * 5248134758333198565351072384794341157147183156845839084056181279546386688929329653096791900160836308706493743710186734647740785 = (5253890509945975132353818318234004867586230843757623055058531365103262069228172074858380377884709870709580278528964918934634572 : Int) * 5248134758333198565351072384794341157147183156845839084056181279546386688929329653096791900160836308706493743710186734647740785 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G014082P06LogY ^ 2) * q11EdgeS004G014082P06LogH1)) = q11EdgeS004G014082P06LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G014082P06LogY ^ 2) 0 5 q11EdgeS004G014082P06LogH1 q11EdgeS004G014082P06LogH0 q11EdgeS004G014082P06LogH1_exact hBridge32
theorem q11EdgeS004G014082P06LogP0_exact : (q11EdgeS004G014082P06LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G014082P06LogP0 := by
  have hBridge1 : q11EdgeS004G014082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G014082P06LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G014082P06LogP1_exact : (q11EdgeS004G014082P06LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G014082P06LogP1 := by
  have hBridge1 : q11EdgeS004G014082P06LogP1 = N3.frac (14204365873604853732361) (4325739355999394335790089) := rfl
  have hBridge2 : q11EdgeS004G014082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G014082P06LogY = N3.frac (-119182070269) (2079841185283) := rfl
  have hInt4 : (2079841185283 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2079841185283 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4325739355999394335790089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-119182070269 : Int) * (-119182070269 : Int) * (4325739355999394335790089 : Int) = (14204365873604853732361 : Int) * 2079841185283 * 2079841185283 := rfl
  have hBridge8 : (q11EdgeS004G014082P06LogY * q11EdgeS004G014082P06LogY) = N3.frac (14204365873604853732361) (4325739355999394335790089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G014082P06LogY ^ 2) = (q11EdgeS004G014082P06LogY * q11EdgeS004G014082P06LogY) := pow_two q11EdgeS004G014082P06LogY
  have hBridge10 : (q11EdgeS004G014082P06LogY ^ 2) = N3.frac (14204365873604853732361) (4325739355999394335790089) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4325739355999394335790089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4325739355999394335790089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (14204365873604853732361 : Int) * (4325739355999394335790089 : Int) = (14204365873604853732361 : Int) * 1 * 4325739355999394335790089 := rfl
  have hBridge15 : (q11EdgeS004G014082P06LogP0 * (q11EdgeS004G014082P06LogY ^ 2)) = N3.frac (14204365873604853732361) (4325739355999394335790089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4325739355999394335790089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4325739355999394335790089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (14204365873604853732361 : Int) * 4325739355999394335790089 = (14204365873604853732361 : Int) * 4325739355999394335790089 := rfl
  have hBridge19 : (q11EdgeS004G014082P06LogP0 * (q11EdgeS004G014082P06LogY ^ 2)) = q11EdgeS004G014082P06LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G014082P06LogY ^ 2) 0 q11EdgeS004G014082P06LogP0 q11EdgeS004G014082P06LogP1 q11EdgeS004G014082P06LogP0_exact hBridge19
theorem q11EdgeS004G014082P06LogP2_exact : (q11EdgeS004G014082P06LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G014082P06LogP2 := by
  have hBridge1 : q11EdgeS004G014082P06LogP2 = N3.frac (201764009871230179557576376269857032218634321) (18712020976042054844981335050914503167115870627921) := rfl
  have hBridge2 : q11EdgeS004G014082P06LogP1 = N3.frac (14204365873604853732361) (4325739355999394335790089) := rfl
  have hBridge3 : q11EdgeS004G014082P06LogY = N3.frac (-119182070269) (2079841185283) := rfl
  have hInt4 : (2079841185283 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2079841185283 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4325739355999394335790089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-119182070269 : Int) * (-119182070269 : Int) * (4325739355999394335790089 : Int) = (14204365873604853732361 : Int) * 2079841185283 * 2079841185283 := rfl
  have hBridge8 : (q11EdgeS004G014082P06LogY * q11EdgeS004G014082P06LogY) = N3.frac (14204365873604853732361) (4325739355999394335790089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G014082P06LogY ^ 2) = (q11EdgeS004G014082P06LogY * q11EdgeS004G014082P06LogY) := pow_two q11EdgeS004G014082P06LogY
  have hBridge10 : (q11EdgeS004G014082P06LogY ^ 2) = N3.frac (14204365873604853732361) (4325739355999394335790089) := hBridge9.trans hBridge8
  have hInt11 : (4325739355999394335790089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4325739355999394335790089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (18712020976042054844981335050914503167115870627921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14204365873604853732361 : Int) * (14204365873604853732361 : Int) * (18712020976042054844981335050914503167115870627921 : Int) = (201764009871230179557576376269857032218634321 : Int) * 4325739355999394335790089 * 4325739355999394335790089 := rfl
  have hBridge15 : (q11EdgeS004G014082P06LogP1 * (q11EdgeS004G014082P06LogY ^ 2)) = N3.frac (201764009871230179557576376269857032218634321) (18712020976042054844981335050914503167115870627921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (18712020976042054844981335050914503167115870627921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (18712020976042054844981335050914503167115870627921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (201764009871230179557576376269857032218634321 : Int) * 18712020976042054844981335050914503167115870627921 = (201764009871230179557576376269857032218634321 : Int) * 18712020976042054844981335050914503167115870627921 := rfl
  have hBridge19 : (q11EdgeS004G014082P06LogP1 * (q11EdgeS004G014082P06LogY ^ 2)) = q11EdgeS004G014082P06LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G014082P06LogY ^ 2) 1 q11EdgeS004G014082P06LogP1 q11EdgeS004G014082P06LogP2 q11EdgeS004G014082P06LogP1_exact hBridge19
theorem q11EdgeS004G014082P06LogP3_exact : (q11EdgeS004G014082P06LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G014082P06LogP3 := by
  have hBridge1 : q11EdgeS004G014082P06LogP3 = N3.frac (2865929816336574801462035338778508541917575160756230830631062961881) (80943325566351316552645947544955535591302612483883579817895551336078474969) := rfl
  have hBridge2 : q11EdgeS004G014082P06LogP2 = N3.frac (201764009871230179557576376269857032218634321) (18712020976042054844981335050914503167115870627921) := rfl
  have hBridge3 : q11EdgeS004G014082P06LogY = N3.frac (-119182070269) (2079841185283) := rfl
  have hInt4 : (2079841185283 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2079841185283 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4325739355999394335790089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-119182070269 : Int) * (-119182070269 : Int) * (4325739355999394335790089 : Int) = (14204365873604853732361 : Int) * 2079841185283 * 2079841185283 := rfl
  have hBridge8 : (q11EdgeS004G014082P06LogY * q11EdgeS004G014082P06LogY) = N3.frac (14204365873604853732361) (4325739355999394335790089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G014082P06LogY ^ 2) = (q11EdgeS004G014082P06LogY * q11EdgeS004G014082P06LogY) := pow_two q11EdgeS004G014082P06LogY
  have hBridge10 : (q11EdgeS004G014082P06LogY ^ 2) = N3.frac (14204365873604853732361) (4325739355999394335790089) := hBridge9.trans hBridge8
  have hInt11 : (18712020976042054844981335050914503167115870627921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4325739355999394335790089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (80943325566351316552645947544955535591302612483883579817895551336078474969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (201764009871230179557576376269857032218634321 : Int) * (14204365873604853732361 : Int) * (80943325566351316552645947544955535591302612483883579817895551336078474969 : Int) = (2865929816336574801462035338778508541917575160756230830631062961881 : Int) * 18712020976042054844981335050914503167115870627921 * 4325739355999394335790089 := rfl
  have hBridge15 : (q11EdgeS004G014082P06LogP2 * (q11EdgeS004G014082P06LogY ^ 2)) = N3.frac (2865929816336574801462035338778508541917575160756230830631062961881) (80943325566351316552645947544955535591302612483883579817895551336078474969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (80943325566351316552645947544955535591302612483883579817895551336078474969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (80943325566351316552645947544955535591302612483883579817895551336078474969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2865929816336574801462035338778508541917575160756230830631062961881 : Int) * 80943325566351316552645947544955535591302612483883579817895551336078474969 = (2865929816336574801462035338778508541917575160756230830631062961881 : Int) * 80943325566351316552645947544955535591302612483883579817895551336078474969 := rfl
  have hBridge19 : (q11EdgeS004G014082P06LogP2 * (q11EdgeS004G014082P06LogY ^ 2)) = q11EdgeS004G014082P06LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G014082P06LogY ^ 2) 2 q11EdgeS004G014082P06LogP2 q11EdgeS004G014082P06LogP3 q11EdgeS004G014082P06LogP2_exact hBridge19
theorem q11EdgeS004G014082P06LogP4_exact : (q11EdgeS004G014082P06LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G014082P06LogP4 := by
  have hBridge1 : q11EdgeS004G014082P06LogP4 = N3.frac (40708715679317869337694937771724414872956854562630059438732464582650433964591510319131041) (350139729007837854858868108212378826613300110682534584803444737958201729863505492254028806824782241) := rfl
  have hBridge2 : q11EdgeS004G014082P06LogP3 = N3.frac (2865929816336574801462035338778508541917575160756230830631062961881) (80943325566351316552645947544955535591302612483883579817895551336078474969) := rfl
  have hBridge3 : q11EdgeS004G014082P06LogY = N3.frac (-119182070269) (2079841185283) := rfl
  have hInt4 : (2079841185283 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2079841185283 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4325739355999394335790089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-119182070269 : Int) * (-119182070269 : Int) * (4325739355999394335790089 : Int) = (14204365873604853732361 : Int) * 2079841185283 * 2079841185283 := rfl
  have hBridge8 : (q11EdgeS004G014082P06LogY * q11EdgeS004G014082P06LogY) = N3.frac (14204365873604853732361) (4325739355999394335790089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G014082P06LogY ^ 2) = (q11EdgeS004G014082P06LogY * q11EdgeS004G014082P06LogY) := pow_two q11EdgeS004G014082P06LogY
  have hBridge10 : (q11EdgeS004G014082P06LogY ^ 2) = N3.frac (14204365873604853732361) (4325739355999394335790089) := hBridge9.trans hBridge8
  have hInt11 : (80943325566351316552645947544955535591302612483883579817895551336078474969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4325739355999394335790089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (350139729007837854858868108212378826613300110682534584803444737958201729863505492254028806824782241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2865929816336574801462035338778508541917575160756230830631062961881 : Int) * (14204365873604853732361 : Int) * (350139729007837854858868108212378826613300110682534584803444737958201729863505492254028806824782241 : Int) = (40708715679317869337694937771724414872956854562630059438732464582650433964591510319131041 : Int) * 80943325566351316552645947544955535591302612483883579817895551336078474969 * 4325739355999394335790089 := rfl
  have hBridge15 : (q11EdgeS004G014082P06LogP3 * (q11EdgeS004G014082P06LogY ^ 2)) = N3.frac (40708715679317869337694937771724414872956854562630059438732464582650433964591510319131041) (350139729007837854858868108212378826613300110682534584803444737958201729863505492254028806824782241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (350139729007837854858868108212378826613300110682534584803444737958201729863505492254028806824782241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (350139729007837854858868108212378826613300110682534584803444737958201729863505492254028806824782241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (40708715679317869337694937771724414872956854562630059438732464582650433964591510319131041 : Int) * 350139729007837854858868108212378826613300110682534584803444737958201729863505492254028806824782241 = (40708715679317869337694937771724414872956854562630059438732464582650433964591510319131041 : Int) * 350139729007837854858868108212378826613300110682534584803444737958201729863505492254028806824782241 := rfl
  have hBridge19 : (q11EdgeS004G014082P06LogP3 * (q11EdgeS004G014082P06LogY ^ 2)) = q11EdgeS004G014082P06LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G014082P06LogY ^ 2) 3 q11EdgeS004G014082P06LogP3 q11EdgeS004G014082P06LogP4 q11EdgeS004G014082P06LogP3_exact hBridge19
theorem q11EdgeS004G014082P06LogP5_exact : (q11EdgeS004G014082P06LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G014082P06LogP5 := by
  have hBridge1 : q11EdgeS004G014082P06LogP5 = N3.frac (578241491753585573757685261412967845201965124497863530541818397978989620105040096711831835328624249371101317801) (1514613205868166974127293617545264403217080276145985305643919561196648395073399611283345425731843090535784630219390111009449) := rfl
  have hBridge2 : q11EdgeS004G014082P06LogP4 = N3.frac (40708715679317869337694937771724414872956854562630059438732464582650433964591510319131041) (350139729007837854858868108212378826613300110682534584803444737958201729863505492254028806824782241) := rfl
  have hBridge3 : q11EdgeS004G014082P06LogY = N3.frac (-119182070269) (2079841185283) := rfl
  have hInt4 : (2079841185283 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2079841185283 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4325739355999394335790089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-119182070269 : Int) * (-119182070269 : Int) * (4325739355999394335790089 : Int) = (14204365873604853732361 : Int) * 2079841185283 * 2079841185283 := rfl
  have hBridge8 : (q11EdgeS004G014082P06LogY * q11EdgeS004G014082P06LogY) = N3.frac (14204365873604853732361) (4325739355999394335790089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G014082P06LogY ^ 2) = (q11EdgeS004G014082P06LogY * q11EdgeS004G014082P06LogY) := pow_two q11EdgeS004G014082P06LogY
  have hBridge10 : (q11EdgeS004G014082P06LogY ^ 2) = N3.frac (14204365873604853732361) (4325739355999394335790089) := hBridge9.trans hBridge8
  have hInt11 : (350139729007837854858868108212378826613300110682534584803444737958201729863505492254028806824782241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4325739355999394335790089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1514613205868166974127293617545264403217080276145985305643919561196648395073399611283345425731843090535784630219390111009449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (40708715679317869337694937771724414872956854562630059438732464582650433964591510319131041 : Int) * (14204365873604853732361 : Int) * (1514613205868166974127293617545264403217080276145985305643919561196648395073399611283345425731843090535784630219390111009449 : Int) = (578241491753585573757685261412967845201965124497863530541818397978989620105040096711831835328624249371101317801 : Int) * 350139729007837854858868108212378826613300110682534584803444737958201729863505492254028806824782241 * 4325739355999394335790089 := rfl
  have hBridge15 : (q11EdgeS004G014082P06LogP4 * (q11EdgeS004G014082P06LogY ^ 2)) = N3.frac (578241491753585573757685261412967845201965124497863530541818397978989620105040096711831835328624249371101317801) (1514613205868166974127293617545264403217080276145985305643919561196648395073399611283345425731843090535784630219390111009449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1514613205868166974127293617545264403217080276145985305643919561196648395073399611283345425731843090535784630219390111009449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1514613205868166974127293617545264403217080276145985305643919561196648395073399611283345425731843090535784630219390111009449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (578241491753585573757685261412967845201965124497863530541818397978989620105040096711831835328624249371101317801 : Int) * 1514613205868166974127293617545264403217080276145985305643919561196648395073399611283345425731843090535784630219390111009449 = (578241491753585573757685261412967845201965124497863530541818397978989620105040096711831835328624249371101317801 : Int) * 1514613205868166974127293617545264403217080276145985305643919561196648395073399611283345425731843090535784630219390111009449 := rfl
  have hBridge19 : (q11EdgeS004G014082P06LogP4 * (q11EdgeS004G014082P06LogY ^ 2)) = q11EdgeS004G014082P06LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G014082P06LogY ^ 2) 4 q11EdgeS004G014082P06LogP4 q11EdgeS004G014082P06LogP5 q11EdgeS004G014082P06LogP4_exact hBridge19
theorem q11EdgeS004G014082P06LogP6_exact : (q11EdgeS004G014082P06LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G014082P06LogP6 := by
  have hBridge1 : q11EdgeS004G014082P06LogP6 = N3.frac (8213553712166993373761937535881185806206693780690137286043785244034935905450715796010374624420577916875012387209294444318020459058161) (6551821953740342680551214845043951709554365896363982572169519548076354977473107801379565578670388057219285928605539537071048142968667175488759550961) := rfl
  have hBridge2 : q11EdgeS004G014082P06LogP5 = N3.frac (578241491753585573757685261412967845201965124497863530541818397978989620105040096711831835328624249371101317801) (1514613205868166974127293617545264403217080276145985305643919561196648395073399611283345425731843090535784630219390111009449) := rfl
  have hBridge3 : q11EdgeS004G014082P06LogY = N3.frac (-119182070269) (2079841185283) := rfl
  have hInt4 : (2079841185283 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2079841185283 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4325739355999394335790089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-119182070269 : Int) * (-119182070269 : Int) * (4325739355999394335790089 : Int) = (14204365873604853732361 : Int) * 2079841185283 * 2079841185283 := rfl
  have hBridge8 : (q11EdgeS004G014082P06LogY * q11EdgeS004G014082P06LogY) = N3.frac (14204365873604853732361) (4325739355999394335790089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G014082P06LogY ^ 2) = (q11EdgeS004G014082P06LogY * q11EdgeS004G014082P06LogY) := pow_two q11EdgeS004G014082P06LogY
  have hBridge10 : (q11EdgeS004G014082P06LogY ^ 2) = N3.frac (14204365873604853732361) (4325739355999394335790089) := hBridge9.trans hBridge8
  have hInt11 : (1514613205868166974127293617545264403217080276145985305643919561196648395073399611283345425731843090535784630219390111009449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4325739355999394335790089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6551821953740342680551214845043951709554365896363982572169519548076354977473107801379565578670388057219285928605539537071048142968667175488759550961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (578241491753585573757685261412967845201965124497863530541818397978989620105040096711831835328624249371101317801 : Int) * (14204365873604853732361 : Int) * (6551821953740342680551214845043951709554365896363982572169519548076354977473107801379565578670388057219285928605539537071048142968667175488759550961 : Int) = (8213553712166993373761937535881185806206693780690137286043785244034935905450715796010374624420577916875012387209294444318020459058161 : Int) * 1514613205868166974127293617545264403217080276145985305643919561196648395073399611283345425731843090535784630219390111009449 * 4325739355999394335790089 := rfl
  have hBridge15 : (q11EdgeS004G014082P06LogP5 * (q11EdgeS004G014082P06LogY ^ 2)) = N3.frac (8213553712166993373761937535881185806206693780690137286043785244034935905450715796010374624420577916875012387209294444318020459058161) (6551821953740342680551214845043951709554365896363982572169519548076354977473107801379565578670388057219285928605539537071048142968667175488759550961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6551821953740342680551214845043951709554365896363982572169519548076354977473107801379565578670388057219285928605539537071048142968667175488759550961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (6551821953740342680551214845043951709554365896363982572169519548076354977473107801379565578670388057219285928605539537071048142968667175488759550961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8213553712166993373761937535881185806206693780690137286043785244034935905450715796010374624420577916875012387209294444318020459058161 : Int) * 6551821953740342680551214845043951709554365896363982572169519548076354977473107801379565578670388057219285928605539537071048142968667175488759550961 = (8213553712166993373761937535881185806206693780690137286043785244034935905450715796010374624420577916875012387209294444318020459058161 : Int) * 6551821953740342680551214845043951709554365896363982572169519548076354977473107801379565578670388057219285928605539537071048142968667175488759550961 := rfl
  have hBridge19 : (q11EdgeS004G014082P06LogP5 * (q11EdgeS004G014082P06LogY ^ 2)) = q11EdgeS004G014082P06LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G014082P06LogY ^ 2) 5 q11EdgeS004G014082P06LogP5 q11EdgeS004G014082P06LogP6 q11EdgeS004G014082P06LogP5_exact hBridge19
def q11EdgeS004G014082P06LogPositive : QI := ⟨((158993392783 : Rat) / 274877906944), ((635973571135 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G014082P06LogPositive_exact : logPos q11EdgeS004G014082P06LogArgument q11EdgeS004G014082P06LogK = q11EdgeS004G014082P06LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G014082P06LogArgument q11EdgeS004G014082P06LogK q11EdgeS004G014082P06LogDown q11EdgeS004G014082P06LogUp q11EdgeS004G014082P06LogY q11EdgeS004G014082P06LogH0 q11EdgeS004G014082P06LogP6 q11EdgeS004G014082P06LogPositive
    q11EdgeS004G014082P06LogDown_exact q11EdgeS004G014082P06LogUp_exact q11EdgeS004G014082P06LogY_exact q11EdgeS004G014082P06LogH0_exact q11EdgeS004G014082P06LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G014082P06LogDown = N3.frac (980329557507) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G014082P06LogUp = N3.frac (245082389377) (274877906944) := rfl
  have hBridge6 : q11EdgeS004G014082P06LogY = N3.frac (-119182070269) (2079841185283) := rfl
  have hBridge7 : q11EdgeS004G014082P06LogH0 = N3.frac (5253890509945975132353818318234004867586230843757623055058531365103262069228172074858380377884709870709580278528964918934634572) (5248134758333198565351072384794341157147183156845839084056181279546386688929329653096791900160836308706493743710186734647740785) := rfl
  have hBridge8 : q11EdgeS004G014082P06LogP6 = N3.frac (8213553712166993373761937535881185806206693780690137286043785244034935905450715796010374624420577916875012387209294444318020459058161) (6551821953740342680551214845043951709554365896363982572169519548076354977473107801379565578670388057219285928605539537071048142968667175488759550961) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (980329557507 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 980329557506 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G014082P06LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2079841185283 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2079841185282 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-119182070269 : Int) * 1 < (0 : Int) * 2079841185283 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 119182070268 rfl
  have hBridge16 : q11EdgeS004G014082P06LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G014082P06LogY) = N3.frac (119182070269) (2079841185283) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-119182070269) (2079841185283))
  have hInt18 : (2079841185283 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (5248134758333198565351072384794341157147183156845839084056181279546386688929329653096791900160836308706493743710186734647740785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (10915286816296630465608369523805791978472067183818943656290095139814472455682630799919470877155307586636656440477218804231020597752540867155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-119182070269 : Int) * (5253890509945975132353818318234004867586230843757623055058531365103262069228172074858380377884709870709580278528964918934634572 : Int) * (10915286816296630465608369523805791978472067183818943656290095139814472455682630799919470877155307586636656440477218804231020597752540867155 : Int) = (-626169547942013451617919350174224572113950204837576190952400341063677474375874346820195018420586265391587101647135688920303506177940739868 : Int) * 2079841185283 * 5248134758333198565351072384794341157147183156845839084056181279546386688929329653096791900160836308706493743710186734647740785 := rfl
  have hBridge22 : (q11EdgeS004G014082P06LogY * q11EdgeS004G014082P06LogH0) = N3.frac (-626169547942013451617919350174224572113950204837576190952400341063677474375874346820195018420586265391587101647135688920303506177940739868) (10915286816296630465608369523805791978472067183818943656290095139814472455682630799919470877155307586636656440477218804231020597752540867155) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (10915286816296630465608369523805791978472067183818943656290095139814472455682630799919470877155307586636656440477218804231020597752540867155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10915286816296630465608369523805791978472067183818943656290095139814472455682630799919470877155307586636656440477218804231020597752540867155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-626169547942013451617919350174224572113950204837576190952400341063677474375874346820195018420586265391587101647135688920303506177940739868 : Int) * (10915286816296630465608369523805791978472067183818943656290095139814472455682630799919470877155307586636656440477218804231020597752540867155 : Int) = (-1252339095884026903235838700348449144227900409675152381904800682127354948751748693640390036841172530783174203294271377840607012355881479736 : Int) * 1 * 10915286816296630465608369523805791978472067183818943656290095139814472455682630799919470877155307586636656440477218804231020597752540867155 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G014082P06LogY * q11EdgeS004G014082P06LogH0)) = N3.frac (-1252339095884026903235838700348449144227900409675152381904800682127354948751748693640390036841172530783174203294271377840607012355881479736) (10915286816296630465608369523805791978472067183818943656290095139814472455682630799919470877155307586636656440477218804231020597752540867155) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2079841185283 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (6551821953740342680551214845043951709554365896363982572169519548076354977473107801379565578670388057219285928605539537071048142968667175488759550961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (13626749138030495115932232115101797701829766521621138252891408625675764638933925293878909815717447680100527270797828666141567887855108780599277429314113081706963 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (119182070269 : Int) * (8213553712166993373761937535881185806206693780690137286043785244034935905450715796010374624420577916875012387209294444318020459058161 : Int) * (13626749138030495115932232115101797701829766521621138252891408625675764638933925293878909815717447680100527270797828666141567887855108780599277429314113081706963 : Int) = (978908335681692404534152620278980195590371594508377217340527365965317044174338350116456738340707800698587367222623567272621622134449381859915309 : Int) * 2079841185283 * 6551821953740342680551214845043951709554365896363982572169519548076354977473107801379565578670388057219285928605539537071048142968667175488759550961 := rfl
  have hBridge32 : ((-q11EdgeS004G014082P06LogY) * q11EdgeS004G014082P06LogP6) = N3.frac (978908335681692404534152620278980195590371594508377217340527365965317044174338350116456738340707800698587367222623567272621622134449381859915309) (13626749138030495115932232115101797701829766521621138252891408625675764638933925293878909815717447680100527270797828666141567887855108780599277429314113081706963) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2079841185283 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2079841185283 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4325739355999394335790089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-119182070269 : Int) * (-119182070269 : Int) * (4325739355999394335790089 : Int) = (14204365873604853732361 : Int) * 2079841185283 * 2079841185283 := rfl
  have hBridge37 : (q11EdgeS004G014082P06LogY * q11EdgeS004G014082P06LogY) = N3.frac (14204365873604853732361) (4325739355999394335790089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G014082P06LogY ^ 2) = (q11EdgeS004G014082P06LogY * q11EdgeS004G014082P06LogY) := pow_two q11EdgeS004G014082P06LogY
  have hBridge39 : (q11EdgeS004G014082P06LogY ^ 2) = N3.frac (14204365873604853732361) (4325739355999394335790089) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4325739355999394335790089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4325739355999394335790089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4325739355999394335790089 - (14204365873604853732361 : Int) * 1) * (4325739355999394335790089 : Int) = (4311534990125789482057728 : Int) * 1 * 4325739355999394335790089 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G014082P06LogY ^ 2)) = N3.frac (4311534990125789482057728) (4325739355999394335790089) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (13626749138030495115932232115101797701829766521621138252891408625675764638933925293878909815717447680100527270797828666141567887855108780599277429314113081706963 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4325739355999394335790089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (13582003184912453895152662863112201321970101471315484744816247614556553301536848977673674984064029759932353145568974864227693922020647528599421382505141974859776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4311534990125789482057728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (978908335681692404534152620278980195590371594508377217340527365965317044174338350116456738340707800698587367222623567272621622134449381859915309 : Int) * 4325739355999394335790089 * (13582003184912453895152662863112201321970101471315484744816247614556553301536848977673674984064029759932353145568974864227693922020647528599421382505141974859776 : Int) = (978908335681692404534152620278980195590371594508377217340527365965317044174338350116456738340707800698587367222623567272621622134449381859915309 : Int) * 13626749138030495115932232115101797701829766521621138252891408625675764638933925293878909815717447680100527270797828666141567887855108780599277429314113081706963 * (4311534990125789482057728 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G014082P06LogY) * q11EdgeS004G014082P06LogP6) / ((1 : Rat) - (q11EdgeS004G014082P06LogY ^ 2))) = N3.frac (978908335681692404534152620278980195590371594508377217340527365965317044174338350116456738340707800698587367222623567272621622134449381859915309) (13582003184912453895152662863112201321970101471315484744816247614556553301536848977673674984064029759932353145568974864227693922020647528599421382505141974859776) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (13582003184912453895152662863112201321970101471315484744816247614556553301536848977673674984064029759932353145568974864227693922020647528599421382505141974859776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (6791001592456226947576331431556100660985050735657742372408123807278276650768424488836837492032014879966176572784487432113846961010323764299710691252570987429888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (978908335681692404534152620278980195590371594508377217340527365965317044174338350116456738340707800698587367222623567272621622134449381859915309 : Int) * (6791001592456226947576331431556100660985050735657742372408123807278276650768424488836837492032014879966176572784487432113846961010323764299710691252570987429888 : Int) = (978908335681692404534152620278980195590371594508377217340527365965317044174338350116456738340707800698587367222623567272621622134449381859915309 : Int) * 1 * 13582003184912453895152662863112201321970101471315484744816247614556553301536848977673674984064029759932353145568974864227693922020647528599421382505141974859776 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G014082P06LogY) * q11EdgeS004G014082P06LogP6) / ((1 : Rat) - (q11EdgeS004G014082P06LogY ^ 2)))) = N3.frac (978908335681692404534152620278980195590371594508377217340527365965317044174338350116456738340707800698587367222623567272621622134449381859915309) (6791001592456226947576331431556100660985050735657742372408123807278276650768424488836837492032014879966176572784487432113846961010323764299710691252570987429888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS004G014082P06LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS004G014082P06LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS004G014082P06LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G014082P06LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((245082389377 : Int) * 1099511627776 - (980329557507 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS004G014082P06LogUp - q11EdgeS004G014082P06LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (980329557507 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (980329557507 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (980329557507 : Int) = (1 : Int) * 1099511627776 * (980329557507 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G014082P06LogUp - q11EdgeS004G014082P06LogDown) / q11EdgeS004G014082P06LogDown) = N3.frac (1) (980329557507) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (10915286816296630465608369523805791978472067183818943656290095139814472455682630799919470877155307586636656440477218804231020597752540867155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (6791001592456226947576331431556100660985050735657742372408123807278276650768424488836837492032014879966176572784487432113846961010323764299710691252570987429888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (7843606839286942124450662803447296263437733599684692440131382997406409531637530284606547303296977186360933941566082984091493239966923947766165848396719490481520640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-1252339095884026903235838700348449144227900409675152381904800682127354948751748693640390036841172530783174203294271377840607012355881479736 : Int) * 6791001592456226947576331431556100660985050735657742372408123807278276650768424488836837492032014879966176572784487432113846961010323764299710691252570987429888 - (978908335681692404534152620278980195590371594508377217340527365965317044174338350116456738340707800698587367222623567272621622134449381859915309 : Int) * 10915286816296630465608369523805791978472067183818943656290095139814472455682630799919470877155307586636656440477218804231020597752540867155) * (7843606839286942124450662803447296263437733599684692440131382997406409531637530284606547303296977186360933941566082984091493239966923947766165848396719490481520640 : Int) = (-899917305234414140911554026706020079712365136288665937353025729043778819228019071129319201750268841957064804473382483088490466664472410698729641162146925337881863 : Int) * 10915286816296630465608369523805791978472067183818943656290095139814472455682630799919470877155307586636656440477218804231020597752540867155 * 6791001592456226947576331431556100660985050735657742372408123807278276650768424488836837492032014879966176572784487432113846961010323764299710691252570987429888 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G014082P06LogY * q11EdgeS004G014082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS004G014082P06LogY) * q11EdgeS004G014082P06LogP6) / ((1 : Rat) - (q11EdgeS004G014082P06LogY ^ 2))))) = N3.frac (-899917305234414140911554026706020079712365136288665937353025729043778819228019071129319201750268841957064804473382483088490466664472410698729641162146925337881863) (7843606839286942124450662803447296263437733599684692440131382997406409531637530284606547303296977186360933941566082984091493239966923947766165848396719490481520640) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G014082P06LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (7843606839286942124450662803447296263437733599684692440131382997406409531637530284606547303296977186360933941566082984091493239966923947766165848396719490481520640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (748024639061636173672739296288232446998380050629109615338457393398896172679665592632918100671479910503476518780334757241391490933124918724648079719230603264000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-899917305234414140911554026706020079712365136288665937353025729043778819228019071129319201750268841957064804473382483088490466664472410698729641162146925337881863 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 7843606839286942124450662803447296263437733599684692440131382997406409531637530284606547303296977186360933941566082984091493239966923947766165848396719490481520640) * (748024639061636173672739296288232446998380050629109615338457393398896172679665592632918100671479910503476518780334757241391490933124918724648079719230603264000000000000000000000 : Int) = (432668367465785394863553633132711916784388158264802665832521776879908491341259071493349210450206451334192643561086268342192713612315567766256196674726447361436883849451528652713 : Int) * 7843606839286942124450662803447296263437733599684692440131382997406409531637530284606547303296977186360933941566082984091493239966923947766165848396719490481520640 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G014082P06LogY * q11EdgeS004G014082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS004G014082P06LogY) * q11EdgeS004G014082P06LogP6) / ((1 : Rat) - (q11EdgeS004G014082P06LogY ^ 2))))) + ((q11EdgeS004G014082P06LogK : Rat) * L2.lo)) = N3.frac (432668367465785394863553633132711916784388158264802665832521776879908491341259071493349210450206451334192643561086268342192713612315567766256196674726447361436883849451528652713) (748024639061636173672739296288232446998380050629109615338457393398896172679665592632918100671479910503476518780334757241391490933124918724648079719230603264000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (10915286816296630465608369523805791978472067183818943656290095139814472455682630799919470877155307586636656440477218804231020597752540867155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (6791001592456226947576331431556100660985050735657742372408123807278276650768424488836837492032014879966176572784487432113846961010323764299710691252570987429888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (7843606839286942124450662803447296263437733599684692440131382997406409531637530284606547303296977186360933941566082984091493239966923947766165848396719490481520640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-1252339095884026903235838700348449144227900409675152381904800682127354948751748693640390036841172530783174203294271377840607012355881479736 : Int) * 6791001592456226947576331431556100660985050735657742372408123807278276650768424488836837492032014879966176572784487432113846961010323764299710691252570987429888 + (978908335681692404534152620278980195590371594508377217340527365965317044174338350116456738340707800698587367222623567272621622134449381859915309 : Int) * 10915286816296630465608369523805791978472067183818943656290095139814472455682630799919470877155307586636656440477218804231020597752540867155) * (7843606839286942124450662803447296263437733599684692440131382997406409531637530284606547303296977186360933941566082984091493239966923947766165848396719490481520640 : Int) = (-899917305234411879633298601996565605819812291844414123594642414692406762609803691246947159028680072941999237438362869351672182404032010942782510584074828933518073 : Int) * 10915286816296630465608369523805791978472067183818943656290095139814472455682630799919470877155307586636656440477218804231020597752540867155 * 6791001592456226947576331431556100660985050735657742372408123807278276650768424488836837492032014879966176572784487432113846961010323764299710691252570987429888 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G014082P06LogY * q11EdgeS004G014082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS004G014082P06LogY) * q11EdgeS004G014082P06LogP6) / ((1 : Rat) - (q11EdgeS004G014082P06LogY ^ 2))))) = N3.frac (-899917305234411879633298601996565605819812291844414123594642414692406762609803691246947159028680072941999237438362869351672182404032010942782510584074828933518073) (7843606839286942124450662803447296263437733599684692440131382997406409531637530284606547303296977186360933941566082984091493239966923947766165848396719490481520640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (7843606839286942124450662803447296263437733599684692440131382997406409531637530284606547303296977186360933941566082984091493239966923947766165848396719490481520640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (980329557507 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (7843606839286942124450662803447296263437733599684692440131382997406409531637530284606547303296977186360933941566082984091493239966923947766165848396719490481520640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-899917305234411879633298601996565605819812291844414123594642414692406762609803691246947159028680072941999237438362869351672182404032010942782510584074828933518073 : Int) * 980329557507 + (1 : Int) * 7843606839286942124450662803447296263437733599684692440131382997406409531637530284606547303296977186360933941566082984091493239966923947766165848396719490481520640) * (7843606839286942124450662803447296263437733599684692440131382997406409531637530284606547303296977186360933941566082984091493239966923947766165848396719490481520640 : Int) = (-899917305226410889783279788098362265045646280963916346168890148727345194897508146636020275420633746012760798253735647839712728469575100453856723426684457850786553 : Int) * 7843606839286942124450662803447296263437733599684692440131382997406409531637530284606547303296977186360933941566082984091493239966923947766165848396719490481520640 * 980329557507 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G014082P06LogY * q11EdgeS004G014082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS004G014082P06LogY) * q11EdgeS004G014082P06LogP6) / ((1 : Rat) - (q11EdgeS004G014082P06LogY ^ 2))))) + ((q11EdgeS004G014082P06LogUp - q11EdgeS004G014082P06LogDown) / q11EdgeS004G014082P06LogDown)) = N3.frac (-899917305226410889783279788098362265045646280963916346168890148727345194897508146636020275420633746012760798253735647839712728469575100453856723426684457850786553) (7843606839286942124450662803447296263437733599684692440131382997406409531637530284606547303296977186360933941566082984091493239966923947766165848396719490481520640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G014082P06LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (7843606839286942124450662803447296263437733599684692440131382997406409531637530284606547303296977186360933941566082984091493239966923947766165848396719490481520640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (748024639061636173672739296288232446998380050629109615338457393398896172679665592632918100671479910503476518780334757241391490933124918724648079719230603264000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-899917305226410889783279788098362265045646280963916346168890148727345194897508146636020275420633746012760798253735647839712728469575100453856723426684457850786553 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 7843606839286942124450662803447296263437733599684692440131382997406409531637530284606547303296977186360933941566082984091493239966923947766165848396719490481520640) * (748024639061636173672739296288232446998380050629109615338457393398896172679665592632918100671479910503476518780334757241391490933124918724648079719230603264000000000000000000000 : Int) = (432668367466548644369180106125317579777930783513539704201469122033346898931232741259842562945521299874394837157253242642113622743982074841467188627186678325607480529939802224727 : Int) * 7843606839286942124450662803447296263437733599684692440131382997406409531637530284606547303296977186360933941566082984091493239966923947766165848396719490481520640 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G014082P06LogY * q11EdgeS004G014082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS004G014082P06LogY) * q11EdgeS004G014082P06LogP6) / ((1 : Rat) - (q11EdgeS004G014082P06LogY ^ 2))))) + ((q11EdgeS004G014082P06LogUp - q11EdgeS004G014082P06LogDown) / q11EdgeS004G014082P06LogDown)) + ((q11EdgeS004G014082P06LogK : Rat) * L2.hi)) = N3.frac (432668367466548644369180106125317579777930783513539704201469122033346898931232741259842562945521299874394837157253242642113622743982074841467188627186678325607480529939802224727) (748024639061636173672739296288232446998380050629109615338457393398896172679665592632918100671479910503476518780334757241391490933124918724648079719230603264000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (748024639061636173672739296288232446998380050629109615338457393398896172679665592632918100671479910503476518780334757241391490933124918724648079719230603264000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (635973571132 : Int) * 748024639061636173672739296288232446998380050629109615338457393398896172679665592632918100671479910503476518780334757241391490933124918724648079719230603264000000000000000000000 ≤ (432668367465785394863553633132711916784388158264802665832521776879908491341259071493349210450206451334192643561086268342192713612315567766256196674726447361436883849451528652713 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 736120663148594044370984151201004500410081456662605760271865458578302380674674677987119275422962738777567578455804071346429361690292842289963884662272996747495193755974828556288 rfl
  have hInt115 : (432668367465785394863553633132711916784388158264802665832521776879908491341259071493349210450206451334192643561086268342192713612315567766256196674726447361436883849451528652713 : Int) * 1099511627776 < ((635973571132 : Int)+1) * 748024639061636173672739296288232446998380050629109615338457393398896172679665592632918100671479910503476518780334757241391490933124918724648079719230603264000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11903975913042129301755145087227946588298593966503855066591934820593792004990914645798825248517171725908940324530685894962129242832076434684195056957606516504806244025171443711 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G014082P06LogY * q11EdgeS004G014082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS004G014082P06LogY) * q11EdgeS004G014082P06LogP6) / ((1 : Rat) - (q11EdgeS004G014082P06LogY ^ 2))))) + ((q11EdgeS004G014082P06LogK : Rat) * L2.lo))) = N3.frac (635973571132) 1099511627776 := root129_rdn_cert (635973571132 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (748024639061636173672739296288232446998380050629109615338457393398896172679665592632918100671479910503476518780334757241391490933124918724648079719230603264000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((635973571135 : Int)-1) * 748024639061636173672739296288232446998380050629109615338457393398896172679665592632918100671479910503476518780334757241391490933124918724648079719230603264000000000000000000000 < (432668367466548644369180106125317579777930783513539704201469122033346898931232741259842562945521299874394837157253242642113622743982074841467188627186678325607480529939802224727 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 79273091355912287763060088330276470492539300627050050885718684389812857252727318328263606140614174858047647693931384280070281669501625137852680543942480140339047401089927217151 rfl
  have hInt119 : (432668367466548644369180106125317579777930783513539704201469122033346898931232741259842562945521299874394837157253242642113622743982074841467188627186678325607480529939802224727 : Int) * 1099511627776 ≤ (635973571135 : Int) * 748024639061636173672739296288232446998380050629109615338457393398896172679665592632918100671479910503476518780334757241391490933124918724648079719230603264000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 668751547705723885909679207957955976505840750002059564452738709009083315426938274304654494530865735645428871086403372961321209263623293586795399175288123123660952598910072782848 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G014082P06LogY * q11EdgeS004G014082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS004G014082P06LogY) * q11EdgeS004G014082P06LogP6) / ((1 : Rat) - (q11EdgeS004G014082P06LogY ^ 2))))) + ((q11EdgeS004G014082P06LogUp - q11EdgeS004G014082P06LogDown) / q11EdgeS004G014082P06LogDown)) + ((q11EdgeS004G014082P06LogK : Rat) * L2.hi))) = N3.frac (635973571135) 1099511627776 := root129_rup_cert (635973571135 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G014082P06LogPositive.lo = N3.frac (158993392783) (274877906944) := rfl
  have hBridge122 : q11EdgeS004G014082P06LogPositive.hi = N3.frac (635973571135) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (635973571132 : Int) * 274877906944 = (158993392783 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G014082P06LogY * q11EdgeS004G014082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS004G014082P06LogY) * q11EdgeS004G014082P06LogP6) / ((1 : Rat) - (q11EdgeS004G014082P06LogY ^ 2))))) + ((q11EdgeS004G014082P06LogK : Rat) * L2.lo))) = q11EdgeS004G014082P06LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (635973571135 : Int) * 1099511627776 = (635973571135 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G014082P06LogY * q11EdgeS004G014082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS004G014082P06LogY) * q11EdgeS004G014082P06LogP6) / ((1 : Rat) - (q11EdgeS004G014082P06LogY ^ 2))))) + ((q11EdgeS004G014082P06LogUp - q11EdgeS004G014082P06LogDown) / q11EdgeS004G014082P06LogDown)) + ((q11EdgeS004G014082P06LogK : Rat) * L2.hi))) = q11EdgeS004G014082P06LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G014082P06LogValue : QI := ⟨((158993392783 : Rat) / 274877906944), ((635973571135 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G014082P06LogValue_exact : logI q11EdgeS004G014082P06LogArgument = q11EdgeS004G014082P06LogValue := by
  refine q11LogI082_exact q11EdgeS004G014082P06LogArgument q11EdgeS004G014082P06LogK q11EdgeS004G014082P06LogPositive q11EdgeS004G014082P06LogValue q11EdgeS004G014082P06LogK_exact q11EdgeS004G014082P06LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G014082P06LogArgument = N3.frac (55994015583442014376262791602440065405665681) (31400701299075361992158195195706792025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (31400701299075361992158195195706792025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 31400701299075361992158195195706792024999999 rfl
  have hInt7 : (0 : Int) * 31400701299075361992158195195706792025000000 < (55994015583442014376262791602440065405665681 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 55994015583442014376262791602440065405665680 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G014082P06LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G014082P06LogPositive.lo = N3.frac (158993392783) (274877906944) := rfl
  have hBridge10 : q11EdgeS004G014082P06LogPositive.hi = N3.frac (635973571135) (1099511627776) := rfl
  have hBridge11 : q11EdgeS004G014082P06LogValue.lo = N3.frac (158993392783) (274877906944) := rfl
  have hBridge12 : q11EdgeS004G014082P06LogValue.hi = N3.frac (635973571135) (1099511627776) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (158993392783 : Int) * 274877906944 = (158993392783 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS004G014082P06LogPositive.lo = q11EdgeS004G014082P06LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (635973571135 : Int) * 1099511627776 = (635973571135 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS004G014082P06LogPositive.hi = q11EdgeS004G014082P06LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G014082P06AtanMagnitude : Rat := ((2112567159101706917347 : Rat) / 1326128683550000000000)
def q11EdgeS004G014082P06AtanReduced : Rat := ((1326128683550000000000 : Rat) / 2112567159101706917347)
def q11EdgeS004G014082P06AtanRatio : Rat := ((-1033186743105120752041 : Rat) / 12428654687056827669388)
def q11EdgeS004G014082P06AtanDown : Rat := ((-22850438489 : Rat) / 274877906944)
def q11EdgeS004G014082P06AtanUp : Rat := ((-91401753955 : Rat) / 1099511627776)
def q11EdgeS004G014082P06AtanIndex : Nat := 3
theorem q11EdgeS004G014082P06AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G014082P06AtanArgument = q11EdgeS004G014082P06AtanMagnitude := by
  have hBridge1 : q11EdgeS004G014082P06AtanArgument = N3.frac (2112567159101706917347) (1326128683550000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1326128683550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1326128683549999999999 rfl
  have hInt5 : (0 : Int) * 1326128683550000000000 ≤ (2112567159101706917347 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2112567159101706917347 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G014082P06AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G014082P06AtanMagnitude = N3.frac (2112567159101706917347) (1326128683550000000000) := rfl
  have hInt8 : (1326128683550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1326128683550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2112567159101706917347 : Int) * 1326128683550000000000 = (2112567159101706917347 : Int) * 1326128683550000000000 := rfl
  have hBridge11 : q11EdgeS004G014082P06AtanArgument = q11EdgeS004G014082P06AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G014082P06AtanReduced_exact : q11AtanPArg082 q11EdgeS004G014082P06AtanMagnitude = q11EdgeS004G014082P06AtanReduced := by
  have hBridge1 : q11EdgeS004G014082P06AtanMagnitude = N3.frac (2112567159101706917347) (1326128683550000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1326128683550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1326128683549999999999 rfl
  have hInt5 : (1 : Int) * 1326128683550000000000 < (2112567159101706917347 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 786438475551706917346 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G014082P06AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1326128683550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2112567159101706917347 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2112567159101706917347 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1326128683550000000000 * (2112567159101706917347 : Int) = (1326128683550000000000 : Int) * 1 * (2112567159101706917347 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G014082P06AtanMagnitude) = N3.frac (1326128683550000000000) (2112567159101706917347) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G014082P06AtanReduced = N3.frac (1326128683550000000000) (2112567159101706917347) := rfl
  have hInt14 : (2112567159101706917347 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2112567159101706917347 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1326128683550000000000 : Int) * 2112567159101706917347 = (1326128683550000000000 : Int) * 2112567159101706917347 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G014082P06AtanMagnitude) = q11EdgeS004G014082P06AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G014082P06AtanIndex_exact : atIdx q11EdgeS004G014082P06AtanReduced = q11EdgeS004G014082P06AtanIndex := by
  have hBridge1 : q11EdgeS004G014082P06AtanReduced = N3.frac (1326128683550000000000) (2112567159101706917347) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (2112567159101706917347 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2112567159101706917346 rfl
  have hInt12 : (1 : Int) * 2112567159101706917347 ≤ (1326128683550000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8496462309298293082653 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G014082P06AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (2112567159101706917347 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2112567159101706917346 rfl
  have hInt24 : (3 : Int) * 2112567159101706917347 ≤ (1326128683550000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4271327991094879247959 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G014082P06AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt35 : 0 < (2112567159101706917347 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2112567159101706917346 rfl
  have hInt36 : (5 : Int) * 2112567159101706917347 ≤ (1326128683550000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 46193672891465413265 rfl
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS004G014082P06AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS004G014082P06AtanIndex]
theorem q11EdgeS004G014082P06AtanRatio_exact : (q11EdgeS004G014082P06AtanReduced - (q11EdgeS004G014082P06AtanIndex : Rat) / 4) / (1 + q11EdgeS004G014082P06AtanReduced * ((q11EdgeS004G014082P06AtanIndex : Rat) / 4)) = q11EdgeS004G014082P06AtanRatio := by
  have hBridge1 : q11EdgeS004G014082P06AtanReduced = N3.frac (1326128683550000000000) (2112567159101706917347) := rfl
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS004G014082P06AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS004G014082P06AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G014082P06AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G014082P06AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (2112567159101706917347 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8450268636406827669388 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1326128683550000000000 : Int) * 4 - (3 : Int) * 2112567159101706917347) * (8450268636406827669388 : Int) = (-1033186743105120752041 : Int) * 2112567159101706917347 * 4 := rfl
  have hBridge16 : (q11EdgeS004G014082P06AtanReduced - ((q11EdgeS004G014082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (-1033186743105120752041) (8450268636406827669388) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (2112567159101706917347 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2112567159101706917347 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1326128683550000000000 : Int) * (3 : Int) * (2112567159101706917347 : Int) = (994596512662500000000 : Int) * 2112567159101706917347 * 4 := rfl
  have hBridge22 : (q11EdgeS004G014082P06AtanReduced * ((q11EdgeS004G014082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (994596512662500000000) (2112567159101706917347) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2112567159101706917347 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2112567159101706917347 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 2112567159101706917347 + (994596512662500000000 : Int) * 1) * (2112567159101706917347 : Int) = (3107163671764206917347 : Int) * 1 * 2112567159101706917347 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G014082P06AtanReduced * ((q11EdgeS004G014082P06AtanIndex : Rat) / (4 : Rat)))) = N3.frac (3107163671764206917347) (2112567159101706917347) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (8450268636406827669388 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2112567159101706917347 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (12428654687056827669388 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3107163671764206917347 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-1033186743105120752041 : Int) * 2112567159101706917347 * (12428654687056827669388 : Int) = (-1033186743105120752041 : Int) * 8450268636406827669388 * (3107163671764206917347 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G014082P06AtanReduced - ((q11EdgeS004G014082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G014082P06AtanReduced * ((q11EdgeS004G014082P06AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-1033186743105120752041) (12428654687056827669388) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G014082P06AtanRatio = N3.frac (-1033186743105120752041) (12428654687056827669388) := rfl
  have hInt35 : (12428654687056827669388 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (12428654687056827669388 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-1033186743105120752041 : Int) * 12428654687056827669388 = (-1033186743105120752041 : Int) * 12428654687056827669388 := rfl
  have hBridge38 : ((q11EdgeS004G014082P06AtanReduced - ((q11EdgeS004G014082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G014082P06AtanReduced * ((q11EdgeS004G014082P06AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G014082P06AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G014082P06AtanDown_exact : rdn q11EdgeS004G014082P06AtanRatio = q11EdgeS004G014082P06AtanDown := by
  have hBridge1 : q11EdgeS004G014082P06AtanRatio = N3.frac (-1033186743105120752041) (12428654687056827669388) := rfl
  have hInt2 : 0 < (12428654687056827669388 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-91401753956 : Int) * 12428654687056827669388 ≤ (-1033186743105120752041 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2359077669657704808112 rfl
  have hInt4 : (-1033186743105120752041 : Int) * 1099511627776 < ((-91401753956 : Int)+1) * 12428654687056827669388 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10069577017399122861275 rfl
  have hBridge5 : (rdn q11EdgeS004G014082P06AtanRatio) = N3.frac (-91401753956) 1099511627776 := root129_rdn_cert (-91401753956 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G014082P06AtanDown = N3.frac (-22850438489) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-91401753956 : Int) * 274877906944 = (-22850438489 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G014082P06AtanRatio) = q11EdgeS004G014082P06AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G014082P06AtanUp_exact : rup q11EdgeS004G014082P06AtanRatio = q11EdgeS004G014082P06AtanUp := by
  have hBridge1 : q11EdgeS004G014082P06AtanRatio = N3.frac (-1033186743105120752041) (12428654687056827669388) := rfl
  have hInt2 : 0 < (12428654687056827669388 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-91401753955 : Int)-1) * 12428654687056827669388 < (-1033186743105120752041 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2359077669657704808111 rfl
  have hInt4 : (-1033186743105120752041 : Int) * 1099511627776 ≤ (-91401753955 : Int) * 12428654687056827669388 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10069577017399122861276 rfl
  have hBridge5 : (rup q11EdgeS004G014082P06AtanRatio) = N3.frac (-91401753955) 1099511627776 := root129_rup_cert (-91401753955 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G014082P06AtanUp = N3.frac (-91401753955) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-91401753955 : Int) * 1099511627776 = (-91401753955 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G014082P06AtanRatio) = q11EdgeS004G014082P06AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G014082P06AtanH0 : Rat := ((8513422309848910167234724162798392653609396845989484955394243406864970426687307178105198390851579068806058628661929013 : Rat) / (3465 * 2 ^ 380))
def q11EdgeS004G014082P06AtanH1 : Rat := ((37489106116551796683029729936404814396718877642147880388563432332276132062687922368717635723387 : Rat) / (3465 * 2 ^ 304))
def q11EdgeS004G014082P06AtanH2 : Rat := ((297464225698700130032895372322502191373019210036940359158226629941170133 : Rat) / (3465 * 2 ^ 228))
def q11EdgeS004G014082P06AtanH3 : Rat := ((562169460118952972591587163865815424795657217375 : Rat) / (693 * 2 ^ 152))
def q11EdgeS004G014082P06AtanH4 : Rat := ((826437218132801404182407 : Rat) / (99 * 2 ^ 76))
def q11EdgeS004G014082P06AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G014082P06AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G014082P06AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G014082P06AtanP1 : Rat := ((522142539139572603121 : Rat) / (1 * 2 ^ 76))
def q11EdgeS004G014082P06AtanP2 : Rat := ((272632831179120107756357039979972178940641 : Rat) / (1 * 2 ^ 152))
def q11EdgeS004G014082P06AtanP3 : Rat := ((142353198724676210793775783507535957567327608747402680510340561 : Rat) / (1 * 2 ^ 228))
def q11EdgeS004G014082P06AtanP4 : Rat := ((74328660636742605165365369115688954326558834594348758229362238541665703857001490881 : Rat) / (1 * 2 ^ 304))
def q11EdgeS004G014082P06AtanP5 : Rat := ((38810155595712385202085959473715160584866190184678587723869667844674946310036888482081074882839113639601 : Rat) / (1 * 2 ^ 380))
def q11EdgeS004G014082P06AtanP6 : Rat := ((20264433187147156767187813044931754713526093657997267694612989492835677984426253890276430498153980309058382268654448201794721 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS004G014082P06AtanH6_exact : hsum (-q11EdgeS004G014082P06AtanDown ^ 2) 6 0 = q11EdgeS004G014082P06AtanH6 := by
  have hBridge1 : q11EdgeS004G014082P06AtanDown = N3.frac (-22850438489) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-22850438489 : Int) * (-22850438489 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (522142539139572603121 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G014082P06AtanDown * q11EdgeS004G014082P06AtanDown) = N3.frac (522142539139572603121) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G014082P06AtanDown ^ 2) = (q11EdgeS004G014082P06AtanDown * q11EdgeS004G014082P06AtanDown) := pow_two q11EdgeS004G014082P06AtanDown
  have hBridge8 : (q11EdgeS004G014082P06AtanDown ^ 2) = N3.frac (522142539139572603121) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G014082P06AtanDown ^ 2)) = N3.frac (-522142539139572603121) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (522142539139572603121) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G014082P06AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G014082P06AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G014082P06AtanH5_exact : hsum (-q11EdgeS004G014082P06AtanDown ^ 2) 5 1 = q11EdgeS004G014082P06AtanH5 := by
  have hBridge1 : q11EdgeS004G014082P06AtanDown = N3.frac (-22850438489) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-22850438489 : Int) * (-22850438489 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (522142539139572603121 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G014082P06AtanDown * q11EdgeS004G014082P06AtanDown) = N3.frac (522142539139572603121) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G014082P06AtanDown ^ 2) = (q11EdgeS004G014082P06AtanDown * q11EdgeS004G014082P06AtanDown) := pow_two q11EdgeS004G014082P06AtanDown
  have hBridge8 : (q11EdgeS004G014082P06AtanDown ^ 2) = N3.frac (522142539139572603121) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G014082P06AtanDown ^ 2)) = N3.frac (-522142539139572603121) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (522142539139572603121) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G014082P06AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G014082P06AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-522142539139572603121 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G014082P06AtanDown ^ 2)) * q11EdgeS004G014082P06AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G014082P06AtanDown ^ 2)) * q11EdgeS004G014082P06AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G014082P06AtanDown ^ 2)) * q11EdgeS004G014082P06AtanH6)) = q11EdgeS004G014082P06AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G014082P06AtanDown ^ 2) 5 0 q11EdgeS004G014082P06AtanH6 q11EdgeS004G014082P06AtanH5 q11EdgeS004G014082P06AtanH6_exact hBridge33
private theorem root158SharedFracBridge_8fe9113e83997014 : q11EdgeS004G014082P06AtanH4 = N3.frac (826437218132801404182407) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS004G014082P06AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G014082P06AtanH4_exact : hsum (-q11EdgeS004G014082P06AtanDown ^ 2) 4 2 = q11EdgeS004G014082P06AtanH4 := by
  have hBridge1 : q11EdgeS004G014082P06AtanDown = N3.frac (-22850438489) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-22850438489 : Int) * (-22850438489 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (522142539139572603121 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G014082P06AtanDown * q11EdgeS004G014082P06AtanDown) = N3.frac (522142539139572603121) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G014082P06AtanDown ^ 2) = (q11EdgeS004G014082P06AtanDown * q11EdgeS004G014082P06AtanDown) := pow_two q11EdgeS004G014082P06AtanDown
  have hBridge8 : (q11EdgeS004G014082P06AtanDown ^ 2) = N3.frac (522142539139572603121) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G014082P06AtanDown ^ 2)) = N3.frac (-522142539139572603121) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (522142539139572603121) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G014082P06AtanH4 = N3.frac (826437218132801404182407) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_8fe9113e83997014
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G014082P06AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-522142539139572603121 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-522142539139572603121 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G014082P06AtanDown ^ 2)) * q11EdgeS004G014082P06AtanH5) = N3.frac (-522142539139572603121) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-522142539139572603121 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (826437218132801404182407 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G014082P06AtanDown ^ 2)) * q11EdgeS004G014082P06AtanH5)) = N3.frac (826437218132801404182407) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (826437218132801404182407 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (826437218132801404182407 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G014082P06AtanDown ^ 2)) * q11EdgeS004G014082P06AtanH5)) = q11EdgeS004G014082P06AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G014082P06AtanDown ^ 2) 4 1 q11EdgeS004G014082P06AtanH5 q11EdgeS004G014082P06AtanH4 q11EdgeS004G014082P06AtanH5_exact hBridge33
private theorem root158SharedFracBridge_9a597895dba30941 : q11EdgeS004G014082P06AtanH3 = N3.frac (562169460118952972591587163865815424795657217375) (((693 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS004G014082P06AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G014082P06AtanH3_exact : hsum (-q11EdgeS004G014082P06AtanDown ^ 2) 3 3 = q11EdgeS004G014082P06AtanH3 := by
  have hBridge1 : q11EdgeS004G014082P06AtanDown = N3.frac (-22850438489) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-22850438489 : Int) * (-22850438489 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (522142539139572603121 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G014082P06AtanDown * q11EdgeS004G014082P06AtanDown) = N3.frac (522142539139572603121) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G014082P06AtanDown ^ 2) = (q11EdgeS004G014082P06AtanDown * q11EdgeS004G014082P06AtanDown) := pow_two q11EdgeS004G014082P06AtanDown
  have hBridge8 : (q11EdgeS004G014082P06AtanDown ^ 2) = N3.frac (522142539139572603121) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G014082P06AtanDown ^ 2)) = N3.frac (-522142539139572603121) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (522142539139572603121) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G014082P06AtanH3 = N3.frac (562169460118952972591587163865815424795657217375) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_9a597895dba30941
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G014082P06AtanH4 = N3.frac (826437218132801404182407) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_8fe9113e83997014
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-522142539139572603121 : Int) * (826437218132801404182407 : Int) * (((99 * 2 ^ 152 : Nat) : Int) : Int) = (-431518027515305758213440005169235601701492247 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G014082P06AtanDown ^ 2)) * q11EdgeS004G014082P06AtanH4) = N3.frac (-431518027515305758213440005169235601701492247) (((99 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 152 : Nat) : Int) + (-431518027515305758213440005169235601701492247 : Int) * 7) * (((693 * 2 ^ 152 : Nat) : Int) : Int) = (562169460118952972591587163865815424795657217375 : Int) * 7 * ((99 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G014082P06AtanDown ^ 2)) * q11EdgeS004G014082P06AtanH4)) = N3.frac (562169460118952972591587163865815424795657217375) (((693 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (562169460118952972591587163865815424795657217375 : Int) * ((693 * 2 ^ 152 : Nat) : Int) = (562169460118952972591587163865815424795657217375 : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G014082P06AtanDown ^ 2)) * q11EdgeS004G014082P06AtanH4)) = q11EdgeS004G014082P06AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G014082P06AtanDown ^ 2) 3 2 q11EdgeS004G014082P06AtanH4 q11EdgeS004G014082P06AtanH3 q11EdgeS004G014082P06AtanH4_exact hBridge33
private theorem root158SharedFracBridge_0c3b6c206074b3d5 : q11EdgeS004G014082P06AtanH2 = N3.frac (297464225698700130032895372322502191373019210036940359158226629941170133) (((3465 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS004G014082P06AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G014082P06AtanH2_exact : hsum (-q11EdgeS004G014082P06AtanDown ^ 2) 2 4 = q11EdgeS004G014082P06AtanH2 := by
  have hBridge1 : q11EdgeS004G014082P06AtanDown = N3.frac (-22850438489) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-22850438489 : Int) * (-22850438489 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (522142539139572603121 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G014082P06AtanDown * q11EdgeS004G014082P06AtanDown) = N3.frac (522142539139572603121) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G014082P06AtanDown ^ 2) = (q11EdgeS004G014082P06AtanDown * q11EdgeS004G014082P06AtanDown) := pow_two q11EdgeS004G014082P06AtanDown
  have hBridge8 : (q11EdgeS004G014082P06AtanDown ^ 2) = N3.frac (522142539139572603121) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G014082P06AtanDown ^ 2)) = N3.frac (-522142539139572603121) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (522142539139572603121) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G014082P06AtanH2 = N3.frac (297464225698700130032895372322502191373019210036940359158226629941170133) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_0c3b6c206074b3d5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G014082P06AtanH3 = N3.frac (562169460118952972591587163865815424795657217375) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_9a597895dba30941
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-522142539139572603121 : Int) * (562169460118952972591587163865815424795657217375 : Int) * (((693 * 2 ^ 228 : Nat) : Int) : Int) = (-293532589333232802074498192474294707253889464037901702450040100427375 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G014082P06AtanDown ^ 2)) * q11EdgeS004G014082P06AtanH3) = N3.frac (-293532589333232802074498192474294707253889464037901702450040100427375) (((693 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 228 : Nat) : Int) + (-293532589333232802074498192474294707253889464037901702450040100427375 : Int) * 5) * (((3465 * 2 ^ 228 : Nat) : Int) : Int) = (297464225698700130032895372322502191373019210036940359158226629941170133 : Int) * 5 * ((693 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G014082P06AtanDown ^ 2)) * q11EdgeS004G014082P06AtanH3)) = N3.frac (297464225698700130032895372322502191373019210036940359158226629941170133) (((3465 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (297464225698700130032895372322502191373019210036940359158226629941170133 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) = (297464225698700130032895372322502191373019210036940359158226629941170133 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G014082P06AtanDown ^ 2)) * q11EdgeS004G014082P06AtanH3)) = q11EdgeS004G014082P06AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G014082P06AtanDown ^ 2) 2 3 q11EdgeS004G014082P06AtanH3 q11EdgeS004G014082P06AtanH2 q11EdgeS004G014082P06AtanH3_exact hBridge33
private theorem root158SharedFracBridge_8fe58b36bc71af88 : q11EdgeS004G014082P06AtanH1 = N3.frac (37489106116551796683029729936404814396718877642147880388563432332276132062687922368717635723387) (((3465 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS004G014082P06AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G014082P06AtanH1_exact : hsum (-q11EdgeS004G014082P06AtanDown ^ 2) 1 5 = q11EdgeS004G014082P06AtanH1 := by
  have hBridge1 : q11EdgeS004G014082P06AtanDown = N3.frac (-22850438489) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-22850438489 : Int) * (-22850438489 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (522142539139572603121 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G014082P06AtanDown * q11EdgeS004G014082P06AtanDown) = N3.frac (522142539139572603121) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G014082P06AtanDown ^ 2) = (q11EdgeS004G014082P06AtanDown * q11EdgeS004G014082P06AtanDown) := pow_two q11EdgeS004G014082P06AtanDown
  have hBridge8 : (q11EdgeS004G014082P06AtanDown ^ 2) = N3.frac (522142539139572603121) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G014082P06AtanDown ^ 2)) = N3.frac (-522142539139572603121) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (522142539139572603121) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G014082P06AtanH1 = N3.frac (37489106116551796683029729936404814396718877642147880388563432332276132062687922368717635723387) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_8fe58b36bc71af88
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G014082P06AtanH2 = N3.frac (297464225698700130032895372322502191373019210036940359158226629941170133) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_0c3b6c206074b3d5
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-522142539139572603121 : Int) * (297464225698700130032895372322502191373019210036940359158226629941170133 : Int) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (-155318726109506191211146385400494019512258272798621523192443171792834356938539961551547785093 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G014082P06AtanDown ^ 2)) * q11EdgeS004G014082P06AtanH2) = N3.frac (-155318726109506191211146385400494019512258272798621523192443171792834356938539961551547785093) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) + (-155318726109506191211146385400494019512258272798621523192443171792834356938539961551547785093 : Int) * 3) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (37489106116551796683029729936404814396718877642147880388563432332276132062687922368717635723387 : Int) * 3 * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G014082P06AtanDown ^ 2)) * q11EdgeS004G014082P06AtanH2)) = N3.frac (37489106116551796683029729936404814396718877642147880388563432332276132062687922368717635723387) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (37489106116551796683029729936404814396718877642147880388563432332276132062687922368717635723387 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) = (37489106116551796683029729936404814396718877642147880388563432332276132062687922368717635723387 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G014082P06AtanDown ^ 2)) * q11EdgeS004G014082P06AtanH2)) = q11EdgeS004G014082P06AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G014082P06AtanDown ^ 2) 1 4 q11EdgeS004G014082P06AtanH2 q11EdgeS004G014082P06AtanH1 q11EdgeS004G014082P06AtanH2_exact hBridge33
private theorem root158SharedFracBridge_629dd1c4aee65e36 : q11EdgeS004G014082P06AtanH0 = N3.frac (8513422309848910167234724162798392653609396845989484955394243406864970426687307178105198390851579068806058628661929013) (((3465 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS004G014082P06AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G014082P06AtanH0_exact : hsum (-q11EdgeS004G014082P06AtanDown ^ 2) 0 6 = q11EdgeS004G014082P06AtanH0 := by
  have hBridge1 : q11EdgeS004G014082P06AtanDown = N3.frac (-22850438489) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-22850438489 : Int) * (-22850438489 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (522142539139572603121 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G014082P06AtanDown * q11EdgeS004G014082P06AtanDown) = N3.frac (522142539139572603121) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G014082P06AtanDown ^ 2) = (q11EdgeS004G014082P06AtanDown * q11EdgeS004G014082P06AtanDown) := pow_two q11EdgeS004G014082P06AtanDown
  have hBridge8 : (q11EdgeS004G014082P06AtanDown ^ 2) = N3.frac (522142539139572603121) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G014082P06AtanDown ^ 2)) = N3.frac (-522142539139572603121) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (522142539139572603121) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G014082P06AtanH0 = N3.frac (8513422309848910167234724162798392653609396845989484955394243406864970426687307178105198390851579068806058628661929013) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_629dd1c4aee65e36
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G014082P06AtanH1 = N3.frac (37489106116551796683029729936404814396718877642147880388563432332276132062687922368717635723387) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_8fe58b36bc71af88
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-522142539139572603121 : Int) * (37489106116551796683029729936404814396718877642147880388563432332276132062687922368717635723387 : Int) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (-19574657057769237174455458888958711053184189770688338633308883491993694452557494929203644971935474656126745488890827 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G014082P06AtanDown ^ 2)) * q11EdgeS004G014082P06AtanH1) = N3.frac (-19574657057769237174455458888958711053184189770688338633308883491993694452557494929203644971935474656126745488890827) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) + (-19574657057769237174455458888958711053184189770688338633308883491993694452557494929203644971935474656126745488890827 : Int) * 1) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (8513422309848910167234724162798392653609396845989484955394243406864970426687307178105198390851579068806058628661929013 : Int) * 1 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G014082P06AtanDown ^ 2)) * q11EdgeS004G014082P06AtanH1)) = N3.frac (8513422309848910167234724162798392653609396845989484955394243406864970426687307178105198390851579068806058628661929013) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8513422309848910167234724162798392653609396845989484955394243406864970426687307178105198390851579068806058628661929013 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) = (8513422309848910167234724162798392653609396845989484955394243406864970426687307178105198390851579068806058628661929013 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G014082P06AtanDown ^ 2)) * q11EdgeS004G014082P06AtanH1)) = q11EdgeS004G014082P06AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G014082P06AtanDown ^ 2) 0 5 q11EdgeS004G014082P06AtanH1 q11EdgeS004G014082P06AtanH0 q11EdgeS004G014082P06AtanH1_exact hBridge33
theorem q11EdgeS004G014082P06AtanP0_exact : (q11EdgeS004G014082P06AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G014082P06AtanP0 := by
  have hBridge1 : q11EdgeS004G014082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G014082P06AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_091483b0c564e3b7 : q11EdgeS004G014082P06AtanP1 = N3.frac (522142539139572603121) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS004G014082P06AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G014082P06AtanP1_exact : (q11EdgeS004G014082P06AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G014082P06AtanP1 := by
  have hBridge1 : q11EdgeS004G014082P06AtanP1 = N3.frac (522142539139572603121) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_091483b0c564e3b7
  have hBridge2 : q11EdgeS004G014082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G014082P06AtanDown = N3.frac (-22850438489) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-22850438489 : Int) * (-22850438489 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (522142539139572603121 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G014082P06AtanDown * q11EdgeS004G014082P06AtanDown) = N3.frac (522142539139572603121) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G014082P06AtanDown ^ 2) = (q11EdgeS004G014082P06AtanDown * q11EdgeS004G014082P06AtanDown) := pow_two q11EdgeS004G014082P06AtanDown
  have hBridge10 : (q11EdgeS004G014082P06AtanDown ^ 2) = N3.frac (522142539139572603121) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (522142539139572603121 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (522142539139572603121 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G014082P06AtanP0 * (q11EdgeS004G014082P06AtanDown ^ 2)) = N3.frac (522142539139572603121) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (522142539139572603121 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (522142539139572603121 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G014082P06AtanP0 * (q11EdgeS004G014082P06AtanDown ^ 2)) = q11EdgeS004G014082P06AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G014082P06AtanDown ^ 2) 0 q11EdgeS004G014082P06AtanP0 q11EdgeS004G014082P06AtanP1 q11EdgeS004G014082P06AtanP0_exact hBridge19
private theorem root158SharedFracBridge_a15514a97c0bcd57 : q11EdgeS004G014082P06AtanP2 = N3.frac (272632831179120107756357039979972178940641) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS004G014082P06AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G014082P06AtanP2_exact : (q11EdgeS004G014082P06AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G014082P06AtanP2 := by
  have hBridge1 : q11EdgeS004G014082P06AtanP2 = N3.frac (272632831179120107756357039979972178940641) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_a15514a97c0bcd57
  have hBridge2 : q11EdgeS004G014082P06AtanP1 = N3.frac (522142539139572603121) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_091483b0c564e3b7
  have hBridge3 : q11EdgeS004G014082P06AtanDown = N3.frac (-22850438489) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-22850438489 : Int) * (-22850438489 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (522142539139572603121 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G014082P06AtanDown * q11EdgeS004G014082P06AtanDown) = N3.frac (522142539139572603121) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G014082P06AtanDown ^ 2) = (q11EdgeS004G014082P06AtanDown * q11EdgeS004G014082P06AtanDown) := pow_two q11EdgeS004G014082P06AtanDown
  have hBridge10 : (q11EdgeS004G014082P06AtanDown ^ 2) = N3.frac (522142539139572603121) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (522142539139572603121 : Int) * (522142539139572603121 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (272632831179120107756357039979972178940641 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G014082P06AtanP1 * (q11EdgeS004G014082P06AtanDown ^ 2)) = N3.frac (272632831179120107756357039979972178940641) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (272632831179120107756357039979972178940641 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (272632831179120107756357039979972178940641 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G014082P06AtanP1 * (q11EdgeS004G014082P06AtanDown ^ 2)) = q11EdgeS004G014082P06AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G014082P06AtanDown ^ 2) 1 q11EdgeS004G014082P06AtanP1 q11EdgeS004G014082P06AtanP2 q11EdgeS004G014082P06AtanP1_exact hBridge19
private theorem root158SharedFracBridge_8266aea9c0d92f88 : q11EdgeS004G014082P06AtanP3 = N3.frac (142353198724676210793775783507535957567327608747402680510340561) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS004G014082P06AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G014082P06AtanP3_exact : (q11EdgeS004G014082P06AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G014082P06AtanP3 := by
  have hBridge1 : q11EdgeS004G014082P06AtanP3 = N3.frac (142353198724676210793775783507535957567327608747402680510340561) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_8266aea9c0d92f88
  have hBridge2 : q11EdgeS004G014082P06AtanP2 = N3.frac (272632831179120107756357039979972178940641) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_a15514a97c0bcd57
  have hBridge3 : q11EdgeS004G014082P06AtanDown = N3.frac (-22850438489) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-22850438489 : Int) * (-22850438489 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (522142539139572603121 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G014082P06AtanDown * q11EdgeS004G014082P06AtanDown) = N3.frac (522142539139572603121) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G014082P06AtanDown ^ 2) = (q11EdgeS004G014082P06AtanDown * q11EdgeS004G014082P06AtanDown) := pow_two q11EdgeS004G014082P06AtanDown
  have hBridge10 : (q11EdgeS004G014082P06AtanDown ^ 2) = N3.frac (522142539139572603121) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (272632831179120107756357039979972178940641 : Int) * (522142539139572603121 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (142353198724676210793775783507535957567327608747402680510340561 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G014082P06AtanP2 * (q11EdgeS004G014082P06AtanDown ^ 2)) = N3.frac (142353198724676210793775783507535957567327608747402680510340561) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (142353198724676210793775783507535957567327608747402680510340561 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (142353198724676210793775783507535957567327608747402680510340561 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G014082P06AtanP2 * (q11EdgeS004G014082P06AtanDown ^ 2)) = q11EdgeS004G014082P06AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G014082P06AtanDown ^ 2) 2 q11EdgeS004G014082P06AtanP2 q11EdgeS004G014082P06AtanP3 q11EdgeS004G014082P06AtanP2_exact hBridge19
private theorem root158SharedFracBridge_f39dad336faf30b2 : q11EdgeS004G014082P06AtanP4 = N3.frac (74328660636742605165365369115688954326558834594348758229362238541665703857001490881) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS004G014082P06AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G014082P06AtanP4_exact : (q11EdgeS004G014082P06AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G014082P06AtanP4 := by
  have hBridge1 : q11EdgeS004G014082P06AtanP4 = N3.frac (74328660636742605165365369115688954326558834594348758229362238541665703857001490881) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_f39dad336faf30b2
  have hBridge2 : q11EdgeS004G014082P06AtanP3 = N3.frac (142353198724676210793775783507535957567327608747402680510340561) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_8266aea9c0d92f88
  have hBridge3 : q11EdgeS004G014082P06AtanDown = N3.frac (-22850438489) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-22850438489 : Int) * (-22850438489 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (522142539139572603121 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G014082P06AtanDown * q11EdgeS004G014082P06AtanDown) = N3.frac (522142539139572603121) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G014082P06AtanDown ^ 2) = (q11EdgeS004G014082P06AtanDown * q11EdgeS004G014082P06AtanDown) := pow_two q11EdgeS004G014082P06AtanDown
  have hBridge10 : (q11EdgeS004G014082P06AtanDown ^ 2) = N3.frac (522142539139572603121) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (142353198724676210793775783507535957567327608747402680510340561 : Int) * (522142539139572603121 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (74328660636742605165365369115688954326558834594348758229362238541665703857001490881 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G014082P06AtanP3 * (q11EdgeS004G014082P06AtanDown ^ 2)) = N3.frac (74328660636742605165365369115688954326558834594348758229362238541665703857001490881) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (74328660636742605165365369115688954326558834594348758229362238541665703857001490881 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (74328660636742605165365369115688954326558834594348758229362238541665703857001490881 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G014082P06AtanP3 * (q11EdgeS004G014082P06AtanDown ^ 2)) = q11EdgeS004G014082P06AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G014082P06AtanDown ^ 2) 3 q11EdgeS004G014082P06AtanP3 q11EdgeS004G014082P06AtanP4 q11EdgeS004G014082P06AtanP3_exact hBridge19
private theorem root158SharedFracBridge_f36c81f37b89accb : q11EdgeS004G014082P06AtanP5 = N3.frac (38810155595712385202085959473715160584866190184678587723869667844674946310036888482081074882839113639601) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS004G014082P06AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G014082P06AtanP5_exact : (q11EdgeS004G014082P06AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G014082P06AtanP5 := by
  have hBridge1 : q11EdgeS004G014082P06AtanP5 = N3.frac (38810155595712385202085959473715160584866190184678587723869667844674946310036888482081074882839113639601) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_f36c81f37b89accb
  have hBridge2 : q11EdgeS004G014082P06AtanP4 = N3.frac (74328660636742605165365369115688954326558834594348758229362238541665703857001490881) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_f39dad336faf30b2
  have hBridge3 : q11EdgeS004G014082P06AtanDown = N3.frac (-22850438489) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-22850438489 : Int) * (-22850438489 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (522142539139572603121 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G014082P06AtanDown * q11EdgeS004G014082P06AtanDown) = N3.frac (522142539139572603121) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G014082P06AtanDown ^ 2) = (q11EdgeS004G014082P06AtanDown * q11EdgeS004G014082P06AtanDown) := pow_two q11EdgeS004G014082P06AtanDown
  have hBridge10 : (q11EdgeS004G014082P06AtanDown ^ 2) = N3.frac (522142539139572603121) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (74328660636742605165365369115688954326558834594348758229362238541665703857001490881 : Int) * (522142539139572603121 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (38810155595712385202085959473715160584866190184678587723869667844674946310036888482081074882839113639601 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G014082P06AtanP4 * (q11EdgeS004G014082P06AtanDown ^ 2)) = N3.frac (38810155595712385202085959473715160584866190184678587723869667844674946310036888482081074882839113639601) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (38810155595712385202085959473715160584866190184678587723869667844674946310036888482081074882839113639601 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (38810155595712385202085959473715160584866190184678587723869667844674946310036888482081074882839113639601 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G014082P06AtanP4 * (q11EdgeS004G014082P06AtanDown ^ 2)) = q11EdgeS004G014082P06AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G014082P06AtanDown ^ 2) 4 q11EdgeS004G014082P06AtanP4 q11EdgeS004G014082P06AtanP5 q11EdgeS004G014082P06AtanP4_exact hBridge19
private theorem root158SharedFracBridge_c9bc5d1ea5ce1750 : q11EdgeS004G014082P06AtanP6 = N3.frac (20264433187147156767187813044931754713526093657997267694612989492835677984426253890276430498153980309058382268654448201794721) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS004G014082P06AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G014082P06AtanP6_exact : (q11EdgeS004G014082P06AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G014082P06AtanP6 := by
  have hBridge1 : q11EdgeS004G014082P06AtanP6 = N3.frac (20264433187147156767187813044931754713526093657997267694612989492835677984426253890276430498153980309058382268654448201794721) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_c9bc5d1ea5ce1750
  have hBridge2 : q11EdgeS004G014082P06AtanP5 = N3.frac (38810155595712385202085959473715160584866190184678587723869667844674946310036888482081074882839113639601) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_f36c81f37b89accb
  have hBridge3 : q11EdgeS004G014082P06AtanDown = N3.frac (-22850438489) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-22850438489 : Int) * (-22850438489 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (522142539139572603121 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G014082P06AtanDown * q11EdgeS004G014082P06AtanDown) = N3.frac (522142539139572603121) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G014082P06AtanDown ^ 2) = (q11EdgeS004G014082P06AtanDown * q11EdgeS004G014082P06AtanDown) := pow_two q11EdgeS004G014082P06AtanDown
  have hBridge10 : (q11EdgeS004G014082P06AtanDown ^ 2) = N3.frac (522142539139572603121) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (38810155595712385202085959473715160584866190184678587723869667844674946310036888482081074882839113639601 : Int) * (522142539139572603121 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (20264433187147156767187813044931754713526093657997267694612989492835677984426253890276430498153980309058382268654448201794721 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G014082P06AtanP5 * (q11EdgeS004G014082P06AtanDown ^ 2)) = N3.frac (20264433187147156767187813044931754713526093657997267694612989492835677984426253890276430498153980309058382268654448201794721) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (20264433187147156767187813044931754713526093657997267694612989492835677984426253890276430498153980309058382268654448201794721 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (20264433187147156767187813044931754713526093657997267694612989492835677984426253890276430498153980309058382268654448201794721 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G014082P06AtanP5 * (q11EdgeS004G014082P06AtanDown ^ 2)) = q11EdgeS004G014082P06AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G014082P06AtanDown ^ 2) 5 q11EdgeS004G014082P06AtanP5 q11EdgeS004G014082P06AtanP6 q11EdgeS004G014082P06AtanP5_exact hBridge19
def q11EdgeS004G014082P06AtanSeries : QI := ⟨((-191082862399426629542682518244928046509379561640212728409871384204460771567747273066678226723682944470380230448081501060172733812253555983664614168029761 : Rat) / (45045 * 2 ^ 494)), ((-191082862397328031776479681572926689824152020169375112855704489074227555363128641212147717655236012956483525200692828597373830797594408517085418711717311 : Rat) / (45045 * 2 ^ 494))⟩
def q11EdgeS004G014082P06AtanShifted : QI := ⟨((123165336302748366350140235865632556949100104968399350683779764759444252657734627138778160716582426125090010164896301102175736760903455962351395576016901302116354642831 : Rat) / (4295825958251953125 * 2 ^ 494)), ((123165336302948504229369470660816645504658587949168041089980471612862209025671159782760694718707171050311968976688578483563077013935769817730736672485329388650627050609 : Rat) / (4295825958251953125 * 2 ^ 494))⟩
def q11EdgeS004G014082P06AtanPositive : QI := ⟨((221966015919918760070812523596535087597684387398051762211827503063517608015855599671975507457206391597487833237186671951464838455766296594943210125043756249626380882831 : Rat) / (4295825958251953125 * 2 ^ 494)), ((221966015920118897951140345606164362638106808247695711807422316193000748957936278606944954506011889197384160708451566487859166240926452335700093831390883873751448923249 : Rat) / (4295825958251953125 * 2 ^ 494))⟩
def q11EdgeS004G014082P06AtanValue : QI := ⟨((34711373541 : Rat) / 34359738368), ((555381976657 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_de70df971a20e787 : q11EdgeS004G014082P06AtanSeries.lo = N3.frac (-191082862399426629542682518244928046509379561640212728409871384204460771567747273066678226723682944470380230448081501060172733812253555983664614168029761) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G014082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_89118ffe7de5967f : q11EdgeS004G014082P06AtanSeries.hi = N3.frac (-191082862397328031776479681572926689824152020169375112855704489074227555363128641212147717655236012956483525200692828597373830797594408517085418711717311) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G014082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G014082P06AtanSeries_exact : atser q11EdgeS004G014082P06AtanRatio = q11EdgeS004G014082P06AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G014082P06AtanRatio q11EdgeS004G014082P06AtanDown q11EdgeS004G014082P06AtanUp q11EdgeS004G014082P06AtanH0 q11EdgeS004G014082P06AtanP6 q11EdgeS004G014082P06AtanSeries
    q11EdgeS004G014082P06AtanDown_exact q11EdgeS004G014082P06AtanUp_exact q11EdgeS004G014082P06AtanH0_exact q11EdgeS004G014082P06AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G014082P06AtanDown = N3.frac (-22850438489) (274877906944) := rfl
  have hBridge5 : q11EdgeS004G014082P06AtanUp = N3.frac (-91401753955) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G014082P06AtanH0 = N3.frac (8513422309848910167234724162798392653609396845989484955394243406864970426687307178105198390851579068806058628661929013) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_629dd1c4aee65e36
  have hBridge7 : q11EdgeS004G014082P06AtanP6 = N3.frac (20264433187147156767187813044931754713526093657997267694612989492835677984426253890276430498153980309058382268654448201794721) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_c9bc5d1ea5ce1750
  have hInt8 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-22850438489 : Int) * 1 < (0 : Int) * 274877906944 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22850438488 rfl
  have hBridge11 : q11EdgeS004G014082P06AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-22850438489 : Int) * (8513422309848910167234724162798392653609396845989484955394243406864970426687307178105198390851579068806058628661929013 : Int) * (((3465 * 2 ^ 418 : Nat) : Int) : Int) = (-194535432822082820660083767706906693439371006461673332314027067713261807063822396710341003401295787840272741364767101287640981357 : Int) * 274877906944 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G014082P06AtanDown * q11EdgeS004G014082P06AtanH0) = N3.frac (-194535432822082820660083767706906693439371006461673332314027067713261807063822396710341003401295787840272741364767101287640981357) (((3465 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS004G014082P06AtanDown) = N3.frac (22850438489) (274877906944) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-22850438489) (274877906944))
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (22850438489 : Int) * (20264433187147156767187813044931754713526093657997267694612989492835677984426253890276430498153980309058382268654448201794721 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (463051184057356331099865215493644854284263819428519568385820953066444965967743614476458530304551155102655773539736741431346931615416569 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS004G014082P06AtanDown) * q11EdgeS004G014082P06AtanP6) = N3.frac (463051184057356331099865215493644854284263819428519568385820953066444965967743614476458530304551155102655773539736741431346931615416569) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (463051184057356331099865215493644854284263819428519568385820953066444965967743614476458530304551155102655773539736741431346931615416569 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (463051184057356331099865215493644854284263819428519568385820953066444965967743614476458530304551155102655773539736741431346931615416569 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS004G014082P06AtanDown) * q11EdgeS004G014082P06AtanP6) / (13 : Rat)) = N3.frac (463051184057356331099865215493644854284263819428519568385820953066444965967743614476458530304551155102655773539736741431346931615416569) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-194535432822082820660083767706906693439371006461673332314027067713261807063822396710341003401295787840272741364767101287640981357 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (463051184057356331099865215493644854284263819428519568385820953066444965967743614476458530304551155102655773539736741431346931615416569 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (-191082862399426629542682518244928046509379561640212728409871384204460771567747273066678226723682944470380230448081501060172733812253555983664614168029761 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS004G014082P06AtanDown * q11EdgeS004G014082P06AtanH0) - (((-q11EdgeS004G014082P06AtanDown) * q11EdgeS004G014082P06AtanP6) / (13 : Rat))) = N3.frac (-191082862399426629542682518244928046509379561640212728409871384204460771567747273066678226723682944470380230448081501060172733812253555983664614168029761) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-194535432822082820660083767706906693439371006461673332314027067713261807063822396710341003401295787840272741364767101287640981357 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (463051184057356331099865215493644854284263819428519568385820953066444965967743614476458530304551155102655773539736741431346931615416569 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (-191082862399423420597977000765553524443436190681372538461602744563851857828542522603064070260434622612765219908576639655662103436635436749428519331206591 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS004G014082P06AtanDown * q11EdgeS004G014082P06AtanH0) + (((-q11EdgeS004G014082P06AtanDown) * q11EdgeS004G014082P06AtanP6) / (13 : Rat))) = N3.frac (-191082862399423420597977000765553524443436190681372538461602744563851857828542522603064070260434622612765219908576639655662103436635436749428519331206591) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-91401753955 : Int) * 274877906944 - (-22850438489 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge44 : (q11EdgeS004G014082P06AtanUp - q11EdgeS004G014082P06AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-191082862399423420597977000765553524443436190681372538461602744563851857828542522603064070260434622612765219908576639655662103436635436749428519331206591 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 494 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (-191082862397328031776479681572926689824152020169375112855704489074227555363128641212147717655236012956483525200692828597373830797594408517085418711717311 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS004G014082P06AtanDown * q11EdgeS004G014082P06AtanH0) + (((-q11EdgeS004G014082P06AtanDown) * q11EdgeS004G014082P06AtanP6) / (13 : Rat))) + (q11EdgeS004G014082P06AtanUp - q11EdgeS004G014082P06AtanDown)) = N3.frac (-191082862397328031776479681572926689824152020169375112855704489074227555363128641212147717655236012956483525200692828597373830797594408517085418711717311) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS004G014082P06AtanSeries.lo = N3.frac (-191082862399426629542682518244928046509379561640212728409871384204460771567747273066678226723682944470380230448081501060172733812253555983664614168029761) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_de70df971a20e787
  have hBridge53 : q11EdgeS004G014082P06AtanSeries.hi = N3.frac (-191082862397328031776479681572926689824152020169375112855704489074227555363128641212147717655236012956483525200692828597373830797594408517085418711717311) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_89118ffe7de5967f
  have hInt54 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-191082862399426629542682518244928046509379561640212728409871384204460771567747273066678226723682944470380230448081501060172733812253555983664614168029761 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (-191082862399426629542682518244928046509379561640212728409871384204460771567747273066678226723682944470380230448081501060172733812253555983664614168029761 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS004G014082P06AtanDown * q11EdgeS004G014082P06AtanH0) - (((-q11EdgeS004G014082P06AtanDown) * q11EdgeS004G014082P06AtanP6) / (13 : Rat))) = q11EdgeS004G014082P06AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-191082862397328031776479681572926689824152020169375112855704489074227555363128641212147717655236012956483525200692828597373830797594408517085418711717311 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (-191082862397328031776479681572926689824152020169375112855704489074227555363128641212147717655236012956483525200692828597373830797594408517085418711717311 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS004G014082P06AtanDown * q11EdgeS004G014082P06AtanH0) + (((-q11EdgeS004G014082P06AtanDown) * q11EdgeS004G014082P06AtanP6) / (13 : Rat))) + (q11EdgeS004G014082P06AtanUp - q11EdgeS004G014082P06AtanDown)) = q11EdgeS004G014082P06AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_28443fda768b1e18 : q11EdgeS004G014082P06AtanShifted.lo = N3.frac (123165336302748366350140235865632556949100104968399350683779764759444252657734627138778160716582426125090010164896301102175736760903455962351395576016901302116354642831) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G014082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9acead89c2cfd2de : q11EdgeS004G014082P06AtanShifted.hi = N3.frac (123165336302948504229369470660816645504658587949168041089980471612862209025671159782760694718707171050311968976688578483563077013935769817730736672485329388650627050609) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G014082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G014082P06AtanShifted_exact : atanS q11EdgeS004G014082P06AtanReduced = q11EdgeS004G014082P06AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G014082P06AtanReduced q11EdgeS004G014082P06AtanRatio q11EdgeS004G014082P06AtanIndex q11EdgeS004G014082P06AtanSeries q11EdgeS004G014082P06AtanShifted
    q11EdgeS004G014082P06AtanIndex_exact q11EdgeS004G014082P06AtanRatio_exact q11EdgeS004G014082P06AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G014082P06AtanSeries.lo = N3.frac (-191082862399426629542682518244928046509379561640212728409871384204460771567747273066678226723682944470380230448081501060172733812253555983664614168029761) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_de70df971a20e787
  have hBridge9 : q11EdgeS004G014082P06AtanSeries.hi = N3.frac (-191082862397328031776479681572926689824152020169375112855704489074227555363128641212147717655236012956483525200692828597373830797594408517085418711717311) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_89118ffe7de5967f
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((643501108793284386802 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (-191082862399426629542682518244928046509379561640212728409871384204460771567747273066678226723682944470380230448081501060172733812253555983664614168029761 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (123165336302748366350140235865632556949100104968399350683779764759444252657734627138778160716582426125090010164896301102175736760903455962351395576016901302116354642831 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS004G014082P06AtanSeries.lo) = N3.frac (123165336302748366350140235865632556949100104968399350683779764759444252657734627138778160716582426125090010164896301102175736760903455962351395576016901302116354642831) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((643501108793284386803 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (-191082862397328031776479681572926689824152020169375112855704489074227555363128641212147717655236012956483525200692828597373830797594408517085418711717311 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (123165336302948504229369470660816645504658587949168041089980471612862209025671159782760694718707171050311968976688578483563077013935769817730736672485329388650627050609 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS004G014082P06AtanSeries.hi) = N3.frac (123165336302948504229369470660816645504658587949168041089980471612862209025671159782760694718707171050311968976688578483563077013935769817730736672485329388650627050609) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G014082P06AtanShifted.lo = N3.frac (123165336302748366350140235865632556949100104968399350683779764759444252657734627138778160716582426125090010164896301102175736760903455962351395576016901302116354642831) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_28443fda768b1e18
  have hBridge21 : q11EdgeS004G014082P06AtanShifted.hi = N3.frac (123165336302948504229369470660816645504658587949168041089980471612862209025671159782760694718707171050311968976688578483563077013935769817730736672485329388650627050609) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_9acead89c2cfd2de
  have hInt22 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (123165336302748366350140235865632556949100104968399350683779764759444252657734627138778160716582426125090010164896301102175736760903455962351395576016901302116354642831 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (123165336302748366350140235865632556949100104968399350683779764759444252657734627138778160716582426125090010164896301102175736760903455962351395576016901302116354642831 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS004G014082P06AtanSeries.lo) = q11EdgeS004G014082P06AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (123165336302948504229369470660816645504658587949168041089980471612862209025671159782760694718707171050311968976688578483563077013935769817730736672485329388650627050609 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (123165336302948504229369470660816645504658587949168041089980471612862209025671159782760694718707171050311968976688578483563077013935769817730736672485329388650627050609 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS004G014082P06AtanSeries.hi) = q11EdgeS004G014082P06AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G014082P06AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_bd11ec68b0a4e0b7 : q11EdgeS004G014082P06AtanPositive.lo = N3.frac (221966015919918760070812523596535087597684387398051762211827503063517608015855599671975507457206391597487833237186671951464838455766296594943210125043756249626380882831) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G014082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0d56341d79db7526 : q11EdgeS004G014082P06AtanPositive.hi = N3.frac (221966015920118897951140345606164362638106808247695711807422316193000748957936278606944954506011889197384160708451566487859166240926452335700093831390883873751448923249) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G014082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G014082P06AtanPositive_exact : atanP q11EdgeS004G014082P06AtanMagnitude = q11EdgeS004G014082P06AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G014082P06AtanMagnitude q11EdgeS004G014082P06AtanReduced q11EdgeS004G014082P06AtanShifted q11EdgeS004G014082P06AtanPositive
    q11EdgeS004G014082P06AtanReduced_exact q11EdgeS004G014082P06AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G014082P06AtanMagnitude = N3.frac (2112567159101706917347) (1326128683550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1326128683550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1326128683549999999999 rfl
  have hInt7 : (1 : Int) * 1326128683550000000000 < (2112567159101706917347 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 786438475551706917346 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G014082P06AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G014082P06AtanShifted.lo = N3.frac (123165336302748366350140235865632556949100104968399350683779764759444252657734627138778160716582426125090010164896301102175736760903455962351395576016901302116354642831) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_28443fda768b1e18
  have hBridge24 : q11EdgeS004G014082P06AtanShifted.hi = N3.frac (123165336302948504229369470660816645504658587949168041089980471612862209025671159782760694718707171050311968976688578483563077013935769817730736672485329388650627050609) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_9acead89c2cfd2de
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) - (123165336302948504229369470660816645504658587949168041089980471612862209025671159782760694718707171050311968976688578483563077013935769817730736672485329388650627050609 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (221966015919918760070812523596535087597684387398051762211827503063517608015855599671975507457206391597487833237186671951464838455766296594943210125043756249626380882831 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G014082P06AtanShifted.hi) = N3.frac (221966015919918760070812523596535087597684387398051762211827503063517608015855599671975507457206391597487833237186671951464838455766296594943210125043756249626380882831) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) - (123165336302748366350140235865632556949100104968399350683779764759444252657734627138778160716582426125090010164896301102175736760903455962351395576016901302116354642831 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (221966015920118897951140345606164362638106808247695711807422316193000748957936278606944954506011889197384160708451566487859166240926452335700093831390883873751448923249 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G014082P06AtanShifted.lo) = N3.frac (221966015920118897951140345606164362638106808247695711807422316193000748957936278606944954506011889197384160708451566487859166240926452335700093831390883873751448923249) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G014082P06AtanPositive.lo = N3.frac (221966015919918760070812523596535087597684387398051762211827503063517608015855599671975507457206391597487833237186671951464838455766296594943210125043756249626380882831) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_bd11ec68b0a4e0b7
  have hBridge46 : q11EdgeS004G014082P06AtanPositive.hi = N3.frac (221966015920118897951140345606164362638106808247695711807422316193000748957936278606944954506011889197384160708451566487859166240926452335700093831390883873751448923249) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_0d56341d79db7526
  have hInt47 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (221966015919918760070812523596535087597684387398051762211827503063517608015855599671975507457206391597487833237186671951464838455766296594943210125043756249626380882831 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (221966015919918760070812523596535087597684387398051762211827503063517608015855599671975507457206391597487833237186671951464838455766296594943210125043756249626380882831 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G014082P06AtanShifted.hi) = q11EdgeS004G014082P06AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (221966015920118897951140345606164362638106808247695711807422316193000748957936278606944954506011889197384160708451566487859166240926452335700093831390883873751448923249 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (221966015920118897951140345606164362638106808247695711807422316193000748957936278606944954506011889197384160708451566487859166240926452335700093831390883873751448923249 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G014082P06AtanShifted.lo) = q11EdgeS004G014082P06AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G014082P06AtanValue_exact : atanI q11EdgeS004G014082P06AtanArgument = q11EdgeS004G014082P06AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G014082P06AtanArgument q11EdgeS004G014082P06AtanMagnitude q11EdgeS004G014082P06AtanPositive q11EdgeS004G014082P06AtanValue
    q11EdgeS004G014082P06AtanMagnitude_exact q11EdgeS004G014082P06AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G014082P06AtanArgument = N3.frac (2112567159101706917347) (1326128683550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1326128683550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1326128683549999999999 rfl
  have hInt7 : (0 : Int) * 1326128683550000000000 ≤ (2112567159101706917347 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2112567159101706917347 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G014082P06AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G014082P06AtanPositive.lo = N3.frac (221966015919918760070812523596535087597684387398051762211827503063517608015855599671975507457206391597487833237186671951464838455766296594943210125043756249626380882831) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_bd11ec68b0a4e0b7
  have hBridge10 : q11EdgeS004G014082P06AtanPositive.hi = N3.frac (221966015920118897951140345606164362638106808247695711807422316193000748957936278606944954506011889197384160708451566487859166240926452335700093831390883873751448923249) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_0d56341d79db7526
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1110763953312 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) ≤ (221966015919918760070812523596535087597684387398051762211827503063517608015855599671975507457206391597487833237186671951464838455766296594943210125043756249626380882831 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 32755415830575315387268798017904357286302043969521389116781952690647912494490959172996665618783280931100375163467995609594311389513283931572276516075036313280741113856 rfl
  have hInt13 : (221966015919918760070812523596535087597684387398051762211827503063517608015855599671975507457206391597487833237186671951464838455766296594943210125043756249626380882831 : Int) * 1099511627776 < ((1110763953312 : Int)+1) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 186962027058461981585518775757147480592519211243515525712047305506734696841659575761877066275740150070297131262100381465914210586226623586586850011924963686719258886143 rfl
  have hBridge14 : (rdn q11EdgeS004G014082P06AtanPositive.lo) = N3.frac (1110763953312) 1099511627776 := root129_rdn_cert (1110763953312 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1110763953314 : Int)-1) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) < (221966015920118897951140345606164362638106808247695711807422316193000748957936278606944954506011889197384160708451566487859166240926452335700093831390883873751448923249 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 33091899520419884722764970240516666446020758638634377228497649269622735265831197696894916203932036704512926133795835408833444791045646656275426891844085240030480564223 rfl
  have hInt17 : (221966015920118897951140345606164362638106808247695711807422316193000748957936278606944954506011889197384160708451566487859166240926452335700093831390883873751448923249 : Int) * 1099511627776 ≤ (1110763953314 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 186625543368617412250022603534535171432800496574402537600331608927759874070319337237978815690591394296884580291772541666675077184694260861883699636155914759969519435776 rfl
  have hBridge18 : (rup q11EdgeS004G014082P06AtanPositive.hi) = N3.frac (1110763953314) 1099511627776 := root129_rup_cert (1110763953314 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G014082P06AtanValue.lo = N3.frac (34711373541) (34359738368) := rfl
  have hBridge20 : q11EdgeS004G014082P06AtanValue.hi = N3.frac (555381976657) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1110763953312 : Int) * 34359738368 = (34711373541 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G014082P06AtanPositive.lo) = q11EdgeS004G014082P06AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1110763953314 : Int) * 549755813888 = (555381976657 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G014082P06AtanPositive.hi) = q11EdgeS004G014082P06AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G014082P06 : EV := ⟨⟨((-47649742797 : Rat) / 549755813888), ((-47649742795 : Rat) / 549755813888)⟩, ⟨((158993392783 : Rat) / 549755813888), ((635973571135 : Rat) / 2199023255552)⟩, ⟨((34711373541 : Rat) / 34359738368), ((555381976657 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS004G014082P06AtU_exact : edge q11EdgeS004G014082P06U q11EdgeS004G014082Y = q11EdgeS004G014082P06 := by
  refine q11Edge082_exact q11EdgeS004G014082P06U q11EdgeS004G014082Y q11EdgeS004G014082P06LogArgument q11EdgeS004G014082P06AtanArgument q11EdgeS004G014082P06LogValue q11EdgeS004G014082P06AtanValue q11EdgeS004G014082P06
    q11EdgeS004G014082P06LogArgument_exact q11EdgeS004G014082P06AtanArgument_exact q11EdgeS004G014082P06LogValue_exact q11EdgeS004G014082P06AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G014082P06U = N3.frac (6337701477305120752041) (5603632866192731045000) := rfl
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
  have hInt18 : (0 : Int) * 5603632866192731045000 ≤ (6337701477305120752041 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6337701477305120752041 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G014082P06U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1120726573238546209 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1120726573238546208 rfl
  have hInt22 : (0 : Int) * 1120726573238546209 ≤ (795677210130000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 795677210130000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G014082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G014082P06LogValue.lo = N3.frac (158993392783) (274877906944) := rfl
  have hBridge25 : q11EdgeS004G014082P06LogValue.hi = N3.frac (635973571135) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (158993392783 : Int) * (549755813888 : Int) = (158993392783 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G014082P06LogValue.lo) = N3.frac (158993392783) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (635973571135 : Int) * (2199023255552 : Int) = (635973571135 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G014082P06LogValue.hi) = N3.frac (635973571135) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G014082P06AtanValue.lo = N3.frac (34711373541) (34359738368) := rfl
  have hBridge37 : q11EdgeS004G014082P06AtanValue.hi = N3.frac (555381976657) (549755813888) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((158993392783 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-390762421105 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G014082P06LogValue.lo) - (1 : Rat)) = N3.frac (-390762421105) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5603632866192731045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (616125949416666211102691950592000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (6337701477305120752041 : Int) * (-390762421105 : Int) * (616125949416666211102691950592000 : Int) = (-495307114702496839176383906045061 : Int) * 5603632866192731045000 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS004G014082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G014082P06LogValue.lo) - (1 : Rat))) = N3.frac (-495307114702496839176383906045061) (616125949416666211102691950592000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1120726573238546209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (23141749902969734491537408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (795677210130000000 : Int) * (34711373541 : Int) * (23141749902969734491537408 : Int) = (16597986093078833636015625 : Int) * 1120726573238546209 * 34359738368 := rfl
  have hBridge52 : (q11EdgeS004G014082Y * q11EdgeS004G014082P06AtanValue.lo) = N3.frac (16597986093078833636015625) (23141749902969734491537408) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (616125949416666211102691950592000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (23141749902969734491537408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (616125949416666211102691950592000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-495307114702496839176383906045061 : Int) * 23141749902969734491537408 + (16597986093078833636015625 : Int) * 616125949416666211102691950592000) * (616125949416666211102691950592000 : Int) = (-53402332960365972451103906045061 : Int) * 616125949416666211102691950592000 * 23141749902969734491537408 := rfl
  have hBridge57 : ((q11EdgeS004G014082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G014082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS004G014082Y * q11EdgeS004G014082P06AtanValue.lo)) = N3.frac (-53402332960365972451103906045061) (616125949416666211102691950592000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((635973571135 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1563049684417 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G014082P06LogValue.hi) - (1 : Rat)) = N3.frac (-1563049684417) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5603632866192731045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (947886076025640324773372231680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (6337701477305120752041 : Int) * (-1563049684417 : Int) * (947886076025640324773372231680000 : Int) = (-762010945694686436853520212203469 : Int) * 5603632866192731045000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS004G014082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G014082P06LogValue.hi) - (1 : Rat))) = N3.frac (-762010945694686436853520212203469) (947886076025640324773372231680000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1120726573238546209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4813483979817704774239780864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (795677210130000000 : Int) * (555381976657 : Int) * (4813483979817704774239780864 : Int) = (3452381107366613624495390625 : Int) * 1120726573238546209 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS004G014082Y * q11EdgeS004G014082P06AtanValue.hi) = N3.frac (3452381107366613624495390625) (4813483979817704774239780864) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (947886076025640324773372231680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4813483979817704774239780864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (12322518988333324222053839011840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-762010945694686436853520212203469 : Int) * 4813483979817704774239780864 + (3452381107366613624495390625 : Int) * 947886076025640324773372231680000) * (12322518988333324222053839011840000 : Int) = (-1068046659172392800387562758645097 : Int) * 947886076025640324773372231680000 * 4813483979817704774239780864 := rfl
  have hBridge77 : ((q11EdgeS004G014082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G014082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS004G014082Y * q11EdgeS004G014082P06AtanValue.hi)) = N3.frac (-1068046659172392800387562758645097) (12322518988333324222053839011840000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (616125949416666211102691950592000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-95299485594 : Int) * 616125949416666211102691950592000 ≤ (-53402332960365972451103906045061 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 235227026093126096345277256433664 rfl
  have hInt80 : (-53402332960365972451103906045061 : Int) * 1099511627776 < ((-95299485594 : Int)+1) * 616125949416666211102691950592000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 380898923323540114757414694158335 rfl
  have hBridge81 : (rdn ((q11EdgeS004G014082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G014082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS004G014082Y * q11EdgeS004G014082P06AtanValue.lo))) = N3.frac (-95299485594) 1099511627776 := root129_rdn_cert (-95299485594 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (12322518988333324222053839011840000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-95299485590 : Int)-1) * 12322518988333324222053839011840000 < (-1068046659172392800387562758645097 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6139239849758942911852139646025727 rfl
  have hInt84 : (-1068046659172392800387562758645097 : Int) * 1099511627776 ≤ (-95299485590 : Int) * 12322518988333324222053839011840000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6183279138574381310201699365814272 rfl
  have hBridge85 : (rup ((q11EdgeS004G014082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G014082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS004G014082Y * q11EdgeS004G014082P06AtanValue.hi))) = N3.frac (-95299485590) 1099511627776 := root129_rup_cert (-95299485590 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G014082P06.g.lo = N3.frac (-47649742797) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-95299485594 : Int) * 549755813888 = (-47649742797 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G014082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G014082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS004G014082Y * q11EdgeS004G014082P06AtanValue.lo))) = q11EdgeS004G014082P06.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G014082P06.g.hi = N3.frac (-47649742795) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-95299485590 : Int) * 549755813888 = (-47649742795 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G014082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G014082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS004G014082Y * q11EdgeS004G014082P06AtanValue.hi))) = q11EdgeS004G014082P06.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G014082P06.l.lo = N3.frac (158993392783) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (158993392783 : Int) * 549755813888 = (158993392783 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G014082P06LogValue.lo) = q11EdgeS004G014082P06.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G014082P06.l.hi = N3.frac (635973571135) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (635973571135 : Int) * 2199023255552 = (635973571135 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G014082P06LogValue.hi) = q11EdgeS004G014082P06.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G014082P06.a.lo = N3.frac (34711373541) (34359738368) := rfl
  have hInt107 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (34711373541 : Int) * 34359738368 = (34711373541 : Int) * 34359738368 := rfl
  have hBridge110 : q11EdgeS004G014082P06AtanValue.lo = q11EdgeS004G014082P06.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G014082P06.a.hi = N3.frac (555381976657) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (555381976657 : Int) * 549755813888 = (555381976657 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS004G014082P06AtanValue.hi = q11EdgeS004G014082P06.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G014082P06_exact : edge (q11EdgeS004G014082X - pinnedEdge 6) q11EdgeS004G014082Y = q11EdgeS004G014082P06 := by
  rw [q11EdgeS004G014082P06U_exact]
  exact q11EdgeS004G014082P06AtU_exact

end Li2Lean.P0.Q11Data
end
