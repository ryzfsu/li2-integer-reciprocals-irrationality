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
def q11EdgeS004G014082P05U : Rat := ((3519077792789606066333 : Rat) / 2801816433096365522500)
def q11EdgeS004G014082P05LogArgument : Rat := ((16340797403706591700900981093461873996066889 : Rat) / 7850175324768840498039548798926698006250000)
def q11EdgeS004G014082P05AtanArgument : Rat := ((3519077792789606066333 : Rat) / 1989193025325000000000)
theorem q11EdgeS004G014082P05U_exact : q11EdgeS004G014082X - pinnedEdge 5 = q11EdgeS004G014082P05U := by
  have hBridge1 : q11EdgeS004G014082X = N3.frac (11941334343497851797041) (5603632866192731045000) := rfl
  have hBridge2 : pinnedEdge 5 = N3.frac (28) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5603632866192731045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2801816433096365522500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11941334343497851797041 : Int) * 32 - (28 : Int) * 5603632866192731045000) * (2801816433096365522500 : Int) = (3519077792789606066333 : Int) * 5603632866192731045000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G014082X - pinnedEdge 5) = N3.frac (3519077792789606066333) (2801816433096365522500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G014082P05U = N3.frac (3519077792789606066333) (2801816433096365522500) := rfl
  have hInt9 : (2801816433096365522500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2801816433096365522500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (3519077792789606066333 : Int) * 2801816433096365522500 = (3519077792789606066333 : Int) * 2801816433096365522500 := rfl
  have hBridge12 : (q11EdgeS004G014082X - pinnedEdge 5) = q11EdgeS004G014082P05U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G014082P05LogArgument_exact : q11EdgeS004G014082P05U ^ 2 + q11EdgeS004G014082Y ^ 2 = q11EdgeS004G014082P05LogArgument := by
  have hBridge1 : q11EdgeS004G014082P05U = N3.frac (3519077792789606066333) (2801816433096365522500) := rfl
  have hInt2 : (2801816433096365522500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2801816433096365522500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (7850175324768840498039548798926698006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3519077792789606066333 : Int) * (3519077792789606066333 : Int) * (7850175324768840498039548798926698006250000 : Int) = (12383908511704965609545356093461873996066889 : Int) * 2801816433096365522500 * 2801816433096365522500 := rfl
  have hBridge6 : (q11EdgeS004G014082P05U * q11EdgeS004G014082P05U) = N3.frac (12383908511704965609545356093461873996066889) (7850175324768840498039548798926698006250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G014082P05U ^ 2) = (q11EdgeS004G014082P05U * q11EdgeS004G014082P05U) := pow_two q11EdgeS004G014082P05U
  have hBridge8 : (q11EdgeS004G014082P05U ^ 2) = N3.frac (12383908511704965609545356093461873996066889) (7850175324768840498039548798926698006250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G014082Y = N3.frac (795677210130000000) (1120726573238546209) := rfl
  have hInt10 : (1120726573238546209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1120726573238546209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1256028051963014479686327807828271681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (795677210130000000 : Int) * (795677210130000000 : Int) * (1256028051963014479686327807828271681 : Int) = (633102222720260174616900000000000000 : Int) * 1120726573238546209 * 1120726573238546209 := rfl
  have hBridge14 : (q11EdgeS004G014082Y * q11EdgeS004G014082Y) = N3.frac (633102222720260174616900000000000000) (1256028051963014479686327807828271681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G014082Y ^ 2) = (q11EdgeS004G014082Y * q11EdgeS004G014082Y) := pow_two q11EdgeS004G014082Y
  have hBridge16 : (q11EdgeS004G014082Y ^ 2) = N3.frac (633102222720260174616900000000000000) (1256028051963014479686327807828271681) := hBridge15.trans hBridge14
  have hInt17 : (7850175324768840498039548798926698006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1256028051963014479686327807828271681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (7850175324768840498039548798926698006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((12383908511704965609545356093461873996066889 : Int) * 1256028051963014479686327807828271681 + (633102222720260174616900000000000000 : Int) * 7850175324768840498039548798926698006250000) * (7850175324768840498039548798926698006250000 : Int) = (16340797403706591700900981093461873996066889 : Int) * 7850175324768840498039548798926698006250000 * 1256028051963014479686327807828271681 := rfl
  have hBridge21 : ((q11EdgeS004G014082P05U ^ 2) + (q11EdgeS004G014082Y ^ 2)) = N3.frac (16340797403706591700900981093461873996066889) (7850175324768840498039548798926698006250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G014082P05LogArgument = N3.frac (16340797403706591700900981093461873996066889) (7850175324768840498039548798926698006250000) := rfl
  have hInt23 : (7850175324768840498039548798926698006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (7850175324768840498039548798926698006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (16340797403706591700900981093461873996066889 : Int) * 7850175324768840498039548798926698006250000 = (16340797403706591700900981093461873996066889 : Int) * 7850175324768840498039548798926698006250000 := rfl
  have hBridge26 : ((q11EdgeS004G014082P05U ^ 2) + (q11EdgeS004G014082Y ^ 2)) = q11EdgeS004G014082P05LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G014082P05AtanArgument_exact : q11EdgeS004G014082P05U / q11EdgeS004G014082Y = q11EdgeS004G014082P05AtanArgument := by
  have hBridge1 : q11EdgeS004G014082P05U = N3.frac (3519077792789606066333) (2801816433096365522500) := rfl
  have hBridge2 : q11EdgeS004G014082Y = N3.frac (795677210130000000) (1120726573238546209) := rfl
  have hInt3 : (2801816433096365522500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1120726573238546209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1989193025325000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (795677210130000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (3519077792789606066333 : Int) * 1120726573238546209 * (1989193025325000000000 : Int) = (3519077792789606066333 : Int) * 2801816433096365522500 * (795677210130000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G014082P05U / q11EdgeS004G014082Y) = N3.frac (3519077792789606066333) (1989193025325000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G014082P05AtanArgument = N3.frac (3519077792789606066333) (1989193025325000000000) := rfl
  have hInt10 : (1989193025325000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1989193025325000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3519077792789606066333 : Int) * 1989193025325000000000 = (3519077792789606066333 : Int) * 1989193025325000000000 := rfl
  have hBridge13 : (q11EdgeS004G014082P05U / q11EdgeS004G014082Y) = q11EdgeS004G014082P05AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G014082P05LogK : Int := 1
def q11EdgeS004G014082P05LogDown : Rat := ((35761336549 : Rat) / 34359738368)
def q11EdgeS004G014082P05LogUp : Rat := ((1144362769569 : Rat) / 1099511627776)
def q11EdgeS004G014082P05LogY : Rat := ((1401598181 : Rat) / 70121074917)
theorem q11EdgeS004G014082P05LogK_exact : logRed q11EdgeS004G014082P05LogArgument = q11EdgeS004G014082P05LogK := by
  have hBridge1 : q11EdgeS004G014082P05LogArgument = N3.frac (16340797403706591700900981093461873996066889) (7850175324768840498039548798926698006250000) := rfl
  have hInt2 : (7850175324768840498039548798926698006250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-1550958753578721351990507691829141739167991 : Int) * 16340797403706591700900981093461873996066889 + (3228450540941449409925575898447104249496199 : Int) * 7850175324768840498039548798926698006250000 = 1 := rfl
  have hBridge4 : q11EdgeS004G014082P05LogArgument.num = (16340797403706591700900981093461873996066889 : Int) ∧ q11EdgeS004G014082P05LogArgument.den = (7850175324768840498039548798926698006250000 : Nat) := N3.canonical hInt2 (-1550958753578721351990507691829141739167991) (3228450540941449409925575898447104249496199) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 143 ≤ 16340797403706591700900981093461873996066889 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (16340797403706591700900981093461873996066889 : Nat) < 2 ^ (143 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 16340797403706591700900981093461873996066889 = 143 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 142 ≤ 7850175324768840498039548798926698006250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (7850175324768840498039548798926698006250000 : Nat) < 2 ^ (142 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 7850175324768840498039548798926698006250000 = 142 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (7850175324768840498039548798926698006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (15700350649537680996079097597853396012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (16340797403706591700900981093461873996066889 : Int) * 1 * (15700350649537680996079097597853396012500000 : Int) = (16340797403706591700900981093461873996066889 : Int) * 7850175324768840498039548798926698006250000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS004G014082P05LogArgument / pow2z (1 : Int)) = N3.frac (16340797403706591700900981093461873996066889) (15700350649537680996079097597853396012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (15700350649537680996079097597853396012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15700350649537680996079097597853396012499999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (16340797403706591700900981093461873996066889 : Int) * 3 ≤ (4 : Int) * 15700350649537680996079097597853396012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13779010387030948881613447111027962061799333 rfl
  have hBridge42 : (q11EdgeS004G014082P05LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (15700350649537680996079097597853396012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15700350649537680996079097597853396012499999 rfl
  have hInt45 : (2 : Int) * 15700350649537680996079097597853396012500000 ≤ (16340797403706591700900981093461873996066889 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17621690912044413110544748084678829963200667 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G014082P05LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (143 : Int) - 142 = 1 := rfl
  have he : (Nat.log2 q11EdgeS004G014082P05LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G014082P05LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 16340797403706591700900981093461873996066889 : Int) - (Nat.log2 7850175324768840498039548798926698006250000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G014082P05LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS004G014082P05LogDown_exact : rdn (q11EdgeS004G014082P05LogArgument / pow2z q11EdgeS004G014082P05LogK) = q11EdgeS004G014082P05LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G014082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G014082P05LogK]
  have hBridge8 : pow2z q11EdgeS004G014082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G014082P05LogArgument = N3.frac (16340797403706591700900981093461873996066889) (7850175324768840498039548798926698006250000) := rfl
  have hInt10 : (7850175324768840498039548798926698006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (15700350649537680996079097597853396012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (16340797403706591700900981093461873996066889 : Int) * 1 * (15700350649537680996079097597853396012500000 : Int) = (16340797403706591700900981093461873996066889 : Int) * 7850175324768840498039548798926698006250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G014082P05LogArgument / pow2z q11EdgeS004G014082P05LogK) = N3.frac (16340797403706591700900981093461873996066889) (15700350649537680996079097597853396012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (15700350649537680996079097597853396012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1144362769568 : Int) * 15700350649537680996079097597853396012500000 ≤ (16340797403706591700900981093461873996066889 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13580893509493171993977315912123398566308864 rfl
  have hInt18 : (16340797403706591700900981093461873996066889 : Int) * 1099511627776 < ((1144362769568 : Int)+1) * 15700350649537680996079097597853396012500000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2119457140044509002101781685729997446191135 rfl
  have hBridge19 : (rdn (q11EdgeS004G014082P05LogArgument / pow2z q11EdgeS004G014082P05LogK)) = N3.frac (1144362769568) 1099511627776 := root129_rdn_cert (1144362769568 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G014082P05LogDown = N3.frac (35761336549) (34359738368) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1144362769568 : Int) * 34359738368 = (35761336549 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G014082P05LogArgument / pow2z q11EdgeS004G014082P05LogK)) = q11EdgeS004G014082P05LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G014082P05LogUp_exact : rup (q11EdgeS004G014082P05LogArgument / pow2z q11EdgeS004G014082P05LogK) = q11EdgeS004G014082P05LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G014082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G014082P05LogK]
  have hBridge8 : pow2z q11EdgeS004G014082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G014082P05LogArgument = N3.frac (16340797403706591700900981093461873996066889) (7850175324768840498039548798926698006250000) := rfl
  have hInt10 : (7850175324768840498039548798926698006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (15700350649537680996079097597853396012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (16340797403706591700900981093461873996066889 : Int) * 1 * (15700350649537680996079097597853396012500000 : Int) = (16340797403706591700900981093461873996066889 : Int) * 7850175324768840498039548798926698006250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G014082P05LogArgument / pow2z q11EdgeS004G014082P05LogK) = N3.frac (16340797403706591700900981093461873996066889) (15700350649537680996079097597853396012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (15700350649537680996079097597853396012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1144362769569 : Int)-1) * 15700350649537680996079097597853396012500000 < (16340797403706591700900981093461873996066889 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13580893509493171993977315912123398566308863 rfl
  have hInt18 : (16340797403706591700900981093461873996066889 : Int) * 1099511627776 ≤ (1144362769569 : Int) * 15700350649537680996079097597853396012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2119457140044509002101781685729997446191136 rfl
  have hBridge19 : (rup (q11EdgeS004G014082P05LogArgument / pow2z q11EdgeS004G014082P05LogK)) = N3.frac (1144362769569) 1099511627776 := root129_rup_cert (1144362769569 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G014082P05LogUp = N3.frac (1144362769569) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1144362769569 : Int) * 1099511627776 = (1144362769569 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G014082P05LogArgument / pow2z q11EdgeS004G014082P05LogK)) = q11EdgeS004G014082P05LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G014082P05LogY_exact : logCoordinate q11EdgeS004G014082P05LogDown = q11EdgeS004G014082P05LogY := by
  have hBridge1 : q11EdgeS004G014082P05LogDown = N3.frac (35761336549) (34359738368) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((35761336549 : Int) * 1 - (1 : Int) * 34359738368) * (34359738368 : Int) = (1401598181 : Int) * 34359738368 * 1 := rfl
  have hBridge7 : (q11EdgeS004G014082P05LogDown - (1 : Rat)) = N3.frac (1401598181) (34359738368) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((35761336549 : Int) * 1 + (1 : Int) * 34359738368) * (34359738368 : Int) = (70121074917 : Int) * 34359738368 * 1 := rfl
  have hBridge13 : (q11EdgeS004G014082P05LogDown + (1 : Rat)) = N3.frac (70121074917) (34359738368) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (70121074917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (70121074917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1401598181 : Int) * 34359738368 * (70121074917 : Int) = (1401598181 : Int) * 34359738368 * (70121074917 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G014082P05LogDown - (1 : Rat)) / (q11EdgeS004G014082P05LogDown + (1 : Rat))) = N3.frac (1401598181) (70121074917) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G014082P05LogDown = ((q11EdgeS004G014082P05LogDown - (1 : Rat)) / (q11EdgeS004G014082P05LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G014082P05LogDown = N3.frac (1401598181) (70121074917) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G014082P05LogY = N3.frac (1401598181) (70121074917) := rfl
  have hInt23 : (70121074917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (70121074917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1401598181 : Int) * 70121074917 = (1401598181 : Int) * 70121074917 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G014082P05LogDown = q11EdgeS004G014082P05LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G014082P05LogH0 : Rat := ((368878185059887084329680709484435862740773463091613944480069409758915552163520361472174345497127738127908171236 : Rat) / 368829053798333499822452431812327659981117859661912880623711505184806633890265491895648291313834626082820775955)
def q11EdgeS004G014082P05LogH1 : Rat := ((25009837236316329652574812875269090538567924324475915501479961187856287708111859447803321 : Rat) / 75011524941293846971104810035073599392220778667955276345524598808501139612016417558843595)
def q11EdgeS004G014082P05LogH2 : Rat := ((3052002039963361790717104231625308534146308260533518219469618910496 : Rat) / 15255655204144800005967235074689416756205221256285877737946696332355)
def q11EdgeS004G014082P05LogH3 : Rat := ((88674892097379445812037144388200477206785005 : Rat) / 620531354054981185083395824239744902069530239)
def q11EdgeS004G014082P05LogH4 : Rat := ((2003862848882208692764 : Rat) / 18028872207556930708593)
def q11EdgeS004G014082P05LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G014082P05LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G014082P05LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G014082P05LogP1 : Rat := ((1964477460982508761 : Rat) / 4916965147515526556889)
def q11EdgeS004G014082P05LogP2 : Rat := ((3859171694708284231439377585441755121 : Rat) / 24176546261882383834418019126223827353358321)
def q11EdgeS004G014082P05LogP3 : Rat := ((7581255812316095648190187219696892196127623121599115081 : Rat) / 118875235356972467578965468114462987710690035763266579776208023369)
def q11EdgeS004G014082P05LogP4 : Rat := ((14893206169237610551056448261935445488925043252924220723647873156929724641 : Rat) / 584505389152939067307310208065508566692629444165885270224867003702606282691037019939041)
def q11EdgeS004G014082P05LogP5 : Rat := ((29257367841232936852463772855347356860946725109201494167973121523809282116951274181100079801 : Rat) / 2873992627000001297317811156979176571281437867495425043821128611829662082261809027758298373874036047398603449)
def q11EdgeS004G014082P05LogP6 : Rat := ((57475439691776583284079444740195144289398959551915990065353800853688185567192151820076318266309714482281636561 : Rat) / 14131321581175597071388144767399141382281175502584105264846536169371628736515351806486297333906102800061382610916264844410050110161)
theorem q11EdgeS004G014082P05LogH6_exact : hsum (q11EdgeS004G014082P05LogY ^ 2) 6 0 = q11EdgeS004G014082P05LogH6 := by
  have hBridge1 : q11EdgeS004G014082P05LogY = N3.frac (1401598181) (70121074917) := rfl
  have hInt2 : (70121074917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (70121074917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4916965147515526556889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1401598181 : Int) * (1401598181 : Int) * (4916965147515526556889 : Int) = (1964477460982508761 : Int) * 70121074917 * 70121074917 := rfl
  have hBridge6 : (q11EdgeS004G014082P05LogY * q11EdgeS004G014082P05LogY) = N3.frac (1964477460982508761) (4916965147515526556889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G014082P05LogY ^ 2) = (q11EdgeS004G014082P05LogY * q11EdgeS004G014082P05LogY) := pow_two q11EdgeS004G014082P05LogY
  have hBridge8 : (q11EdgeS004G014082P05LogY ^ 2) = N3.frac (1964477460982508761) (4916965147515526556889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G014082P05LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G014082P05LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G014082P05LogH5_exact : hsum (q11EdgeS004G014082P05LogY ^ 2) 5 1 = q11EdgeS004G014082P05LogH5 := by
  have hBridge1 : q11EdgeS004G014082P05LogY = N3.frac (1401598181) (70121074917) := rfl
  have hInt2 : (70121074917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (70121074917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4916965147515526556889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1401598181 : Int) * (1401598181 : Int) * (4916965147515526556889 : Int) = (1964477460982508761 : Int) * 70121074917 * 70121074917 := rfl
  have hBridge6 : (q11EdgeS004G014082P05LogY * q11EdgeS004G014082P05LogY) = N3.frac (1964477460982508761) (4916965147515526556889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G014082P05LogY ^ 2) = (q11EdgeS004G014082P05LogY * q11EdgeS004G014082P05LogY) := pow_two q11EdgeS004G014082P05LogY
  have hBridge8 : (q11EdgeS004G014082P05LogY ^ 2) = N3.frac (1964477460982508761) (4916965147515526556889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G014082P05LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G014082P05LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4916965147515526556889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1964477460982508761 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4916965147515526556889 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G014082P05LogY ^ 2) * q11EdgeS004G014082P05LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G014082P05LogY ^ 2) * q11EdgeS004G014082P05LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G014082P05LogY ^ 2) * q11EdgeS004G014082P05LogH6)) = q11EdgeS004G014082P05LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G014082P05LogY ^ 2) 5 0 q11EdgeS004G014082P05LogH6 q11EdgeS004G014082P05LogH5 q11EdgeS004G014082P05LogH6_exact hBridge32
theorem q11EdgeS004G014082P05LogH4_exact : hsum (q11EdgeS004G014082P05LogY ^ 2) 4 2 = q11EdgeS004G014082P05LogH4 := by
  have hBridge1 : q11EdgeS004G014082P05LogY = N3.frac (1401598181) (70121074917) := rfl
  have hInt2 : (70121074917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (70121074917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4916965147515526556889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1401598181 : Int) * (1401598181 : Int) * (4916965147515526556889 : Int) = (1964477460982508761 : Int) * 70121074917 * 70121074917 := rfl
  have hBridge6 : (q11EdgeS004G014082P05LogY * q11EdgeS004G014082P05LogY) = N3.frac (1964477460982508761) (4916965147515526556889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G014082P05LogY ^ 2) = (q11EdgeS004G014082P05LogY * q11EdgeS004G014082P05LogY) := pow_two q11EdgeS004G014082P05LogY
  have hBridge8 : (q11EdgeS004G014082P05LogY ^ 2) = N3.frac (1964477460982508761) (4916965147515526556889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G014082P05LogH4 = N3.frac (2003862848882208692764) (18028872207556930708593) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G014082P05LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4916965147515526556889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (54086616622670792125779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1964477460982508761 : Int) * (1 : Int) * (54086616622670792125779 : Int) = (1964477460982508761 : Int) * 4916965147515526556889 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G014082P05LogY ^ 2) * q11EdgeS004G014082P05LogH5) = N3.frac (1964477460982508761) (54086616622670792125779) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (54086616622670792125779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (18028872207556930708593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 54086616622670792125779 + (1964477460982508761 : Int) * 9) * (18028872207556930708593 : Int) = (2003862848882208692764 : Int) * 9 * 54086616622670792125779 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G014082P05LogY ^ 2) * q11EdgeS004G014082P05LogH5)) = N3.frac (2003862848882208692764) (18028872207556930708593) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (18028872207556930708593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (18028872207556930708593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2003862848882208692764 : Int) * 18028872207556930708593 = (2003862848882208692764 : Int) * 18028872207556930708593 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G014082P05LogY ^ 2) * q11EdgeS004G014082P05LogH5)) = q11EdgeS004G014082P05LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G014082P05LogY ^ 2) 4 1 q11EdgeS004G014082P05LogH5 q11EdgeS004G014082P05LogH4 q11EdgeS004G014082P05LogH5_exact hBridge32
theorem q11EdgeS004G014082P05LogH3_exact : hsum (q11EdgeS004G014082P05LogY ^ 2) 3 3 = q11EdgeS004G014082P05LogH3 := by
  have hBridge1 : q11EdgeS004G014082P05LogY = N3.frac (1401598181) (70121074917) := rfl
  have hInt2 : (70121074917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (70121074917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4916965147515526556889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1401598181 : Int) * (1401598181 : Int) * (4916965147515526556889 : Int) = (1964477460982508761 : Int) * 70121074917 * 70121074917 := rfl
  have hBridge6 : (q11EdgeS004G014082P05LogY * q11EdgeS004G014082P05LogY) = N3.frac (1964477460982508761) (4916965147515526556889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G014082P05LogY ^ 2) = (q11EdgeS004G014082P05LogY * q11EdgeS004G014082P05LogY) := pow_two q11EdgeS004G014082P05LogY
  have hBridge8 : (q11EdgeS004G014082P05LogY ^ 2) = N3.frac (1964477460982508761) (4916965147515526556889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G014082P05LogH3 = N3.frac (88674892097379445812037144388200477206785005) (620531354054981185083395824239744902069530239) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G014082P05LogH4 = N3.frac (2003862848882208692764) (18028872207556930708593) := rfl
  have hInt19 : (4916965147515526556889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (18028872207556930708593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (88647336293568740726199403462820700295647177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1964477460982508761 : Int) * (2003862848882208692764 : Int) * (88647336293568740726199403462820700295647177 : Int) = (3936543401529297976820132197110987305404 : Int) * 4916965147515526556889 * 18028872207556930708593 := rfl
  have hBridge23 : ((q11EdgeS004G014082P05LogY ^ 2) * q11EdgeS004G014082P05LogH4) = N3.frac (3936543401529297976820132197110987305404) (88647336293568740726199403462820700295647177) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (88647336293568740726199403462820700295647177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (620531354054981185083395824239744902069530239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 88647336293568740726199403462820700295647177 + (3936543401529297976820132197110987305404 : Int) * 7) * (620531354054981185083395824239744902069530239 : Int) = (88674892097379445812037144388200477206785005 : Int) * 7 * 88647336293568740726199403462820700295647177 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G014082P05LogY ^ 2) * q11EdgeS004G014082P05LogH4)) = N3.frac (88674892097379445812037144388200477206785005) (620531354054981185083395824239744902069530239) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (620531354054981185083395824239744902069530239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (620531354054981185083395824239744902069530239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (88674892097379445812037144388200477206785005 : Int) * 620531354054981185083395824239744902069530239 = (88674892097379445812037144388200477206785005 : Int) * 620531354054981185083395824239744902069530239 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G014082P05LogY ^ 2) * q11EdgeS004G014082P05LogH4)) = q11EdgeS004G014082P05LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G014082P05LogY ^ 2) 3 2 q11EdgeS004G014082P05LogH4 q11EdgeS004G014082P05LogH3 q11EdgeS004G014082P05LogH4_exact hBridge32
theorem q11EdgeS004G014082P05LogH2_exact : hsum (q11EdgeS004G014082P05LogY ^ 2) 2 4 = q11EdgeS004G014082P05LogH2 := by
  have hBridge1 : q11EdgeS004G014082P05LogY = N3.frac (1401598181) (70121074917) := rfl
  have hInt2 : (70121074917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (70121074917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4916965147515526556889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1401598181 : Int) * (1401598181 : Int) * (4916965147515526556889 : Int) = (1964477460982508761 : Int) * 70121074917 * 70121074917 := rfl
  have hBridge6 : (q11EdgeS004G014082P05LogY * q11EdgeS004G014082P05LogY) = N3.frac (1964477460982508761) (4916965147515526556889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G014082P05LogY ^ 2) = (q11EdgeS004G014082P05LogY * q11EdgeS004G014082P05LogY) := pow_two q11EdgeS004G014082P05LogY
  have hBridge8 : (q11EdgeS004G014082P05LogY ^ 2) = N3.frac (1964477460982508761) (4916965147515526556889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G014082P05LogH2 = N3.frac (3052002039963361790717104231625308534146308260533518219469618910496) (15255655204144800005967235074689416756205221256285877737946696332355) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G014082P05LogH3 = N3.frac (88674892097379445812037144388200477206785005) (620531354054981185083395824239744902069530239) := rfl
  have hInt19 : (4916965147515526556889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (620531354054981185083395824239744902069530239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3051131040828960001193447014937883351241044251257175547589339266471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1964477460982508761 : Int) * (88674892097379445812037144388200477206785005 : Int) * (3051131040828960001193447014937883351241044251257175547589339266471 : Int) = (174199826880357904731443337485036581052801855268534376055928805 : Int) * 4916965147515526556889 * 620531354054981185083395824239744902069530239 := rfl
  have hBridge23 : ((q11EdgeS004G014082P05LogY ^ 2) * q11EdgeS004G014082P05LogH3) = N3.frac (174199826880357904731443337485036581052801855268534376055928805) (3051131040828960001193447014937883351241044251257175547589339266471) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3051131040828960001193447014937883351241044251257175547589339266471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (15255655204144800005967235074689416756205221256285877737946696332355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3051131040828960001193447014937883351241044251257175547589339266471 + (174199826880357904731443337485036581052801855268534376055928805 : Int) * 5) * (15255655204144800005967235074689416756205221256285877737946696332355 : Int) = (3052002039963361790717104231625308534146308260533518219469618910496 : Int) * 5 * 3051131040828960001193447014937883351241044251257175547589339266471 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G014082P05LogY ^ 2) * q11EdgeS004G014082P05LogH3)) = N3.frac (3052002039963361790717104231625308534146308260533518219469618910496) (15255655204144800005967235074689416756205221256285877737946696332355) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (15255655204144800005967235074689416756205221256285877737946696332355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (15255655204144800005967235074689416756205221256285877737946696332355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3052002039963361790717104231625308534146308260533518219469618910496 : Int) * 15255655204144800005967235074689416756205221256285877737946696332355 = (3052002039963361790717104231625308534146308260533518219469618910496 : Int) * 15255655204144800005967235074689416756205221256285877737946696332355 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G014082P05LogY ^ 2) * q11EdgeS004G014082P05LogH3)) = q11EdgeS004G014082P05LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G014082P05LogY ^ 2) 2 3 q11EdgeS004G014082P05LogH3 q11EdgeS004G014082P05LogH2 q11EdgeS004G014082P05LogH3_exact hBridge32
theorem q11EdgeS004G014082P05LogH1_exact : hsum (q11EdgeS004G014082P05LogY ^ 2) 1 5 = q11EdgeS004G014082P05LogH1 := by
  have hBridge1 : q11EdgeS004G014082P05LogY = N3.frac (1401598181) (70121074917) := rfl
  have hInt2 : (70121074917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (70121074917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4916965147515526556889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1401598181 : Int) * (1401598181 : Int) * (4916965147515526556889 : Int) = (1964477460982508761 : Int) * 70121074917 * 70121074917 := rfl
  have hBridge6 : (q11EdgeS004G014082P05LogY * q11EdgeS004G014082P05LogY) = N3.frac (1964477460982508761) (4916965147515526556889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G014082P05LogY ^ 2) = (q11EdgeS004G014082P05LogY * q11EdgeS004G014082P05LogY) := pow_two q11EdgeS004G014082P05LogY
  have hBridge8 : (q11EdgeS004G014082P05LogY ^ 2) = N3.frac (1964477460982508761) (4916965147515526556889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G014082P05LogH1 = N3.frac (25009837236316329652574812875269090538567924324475915501479961187856287708111859447803321) (75011524941293846971104810035073599392220778667955276345524598808501139612016417558843595) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G014082P05LogH2 = N3.frac (3052002039963361790717104231625308534146308260533518219469618910496) (15255655204144800005967235074689416756205221256285877737946696332355) := rfl
  have hInt19 : (4916965147515526556889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (15255655204144800005967235074689416756205221256285877737946696332355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (75011524941293846971104810035073599392220778667955276345524598808501139612016417558843595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1964477460982508761 : Int) * (3052002039963361790717104231625308534146308260533518219469618910496 : Int) * (75011524941293846971104810035073599392220778667955276345524598808501139612016417558843595 : Int) = (5995589218380662206542863577890741160998101824156719638428251689241170773053594855456 : Int) * 4916965147515526556889 * 15255655204144800005967235074689416756205221256285877737946696332355 := rfl
  have hBridge23 : ((q11EdgeS004G014082P05LogY ^ 2) * q11EdgeS004G014082P05LogH2) = N3.frac (5995589218380662206542863577890741160998101824156719638428251689241170773053594855456) (75011524941293846971104810035073599392220778667955276345524598808501139612016417558843595) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (75011524941293846971104810035073599392220778667955276345524598808501139612016417558843595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (75011524941293846971104810035073599392220778667955276345524598808501139612016417558843595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 75011524941293846971104810035073599392220778667955276345524598808501139612016417558843595 + (5995589218380662206542863577890741160998101824156719638428251689241170773053594855456 : Int) * 3) * (75011524941293846971104810035073599392220778667955276345524598808501139612016417558843595 : Int) = (25009837236316329652574812875269090538567924324475915501479961187856287708111859447803321 : Int) * 3 * 75011524941293846971104810035073599392220778667955276345524598808501139612016417558843595 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G014082P05LogY ^ 2) * q11EdgeS004G014082P05LogH2)) = N3.frac (25009837236316329652574812875269090538567924324475915501479961187856287708111859447803321) (75011524941293846971104810035073599392220778667955276345524598808501139612016417558843595) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (75011524941293846971104810035073599392220778667955276345524598808501139612016417558843595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (75011524941293846971104810035073599392220778667955276345524598808501139612016417558843595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (25009837236316329652574812875269090538567924324475915501479961187856287708111859447803321 : Int) * 75011524941293846971104810035073599392220778667955276345524598808501139612016417558843595 = (25009837236316329652574812875269090538567924324475915501479961187856287708111859447803321 : Int) * 75011524941293846971104810035073599392220778667955276345524598808501139612016417558843595 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G014082P05LogY ^ 2) * q11EdgeS004G014082P05LogH2)) = q11EdgeS004G014082P05LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G014082P05LogY ^ 2) 1 4 q11EdgeS004G014082P05LogH2 q11EdgeS004G014082P05LogH1 q11EdgeS004G014082P05LogH2_exact hBridge32
theorem q11EdgeS004G014082P05LogH0_exact : hsum (q11EdgeS004G014082P05LogY ^ 2) 0 6 = q11EdgeS004G014082P05LogH0 := by
  have hBridge1 : q11EdgeS004G014082P05LogY = N3.frac (1401598181) (70121074917) := rfl
  have hInt2 : (70121074917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (70121074917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4916965147515526556889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1401598181 : Int) * (1401598181 : Int) * (4916965147515526556889 : Int) = (1964477460982508761 : Int) * 70121074917 * 70121074917 := rfl
  have hBridge6 : (q11EdgeS004G014082P05LogY * q11EdgeS004G014082P05LogY) = N3.frac (1964477460982508761) (4916965147515526556889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G014082P05LogY ^ 2) = (q11EdgeS004G014082P05LogY * q11EdgeS004G014082P05LogY) := pow_two q11EdgeS004G014082P05LogY
  have hBridge8 : (q11EdgeS004G014082P05LogY ^ 2) = N3.frac (1964477460982508761) (4916965147515526556889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G014082P05LogH0 = N3.frac (368878185059887084329680709484435862740773463091613944480069409758915552163520361472174345497127738127908171236) (368829053798333499822452431812327659981117859661912880623711505184806633890265491895648291313834626082820775955) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G014082P05LogH1 = N3.frac (25009837236316329652574812875269090538567924324475915501479961187856287708111859447803321) (75011524941293846971104810035073599392220778667955276345524598808501139612016417558843595) := rfl
  have hInt19 : (4916965147515526556889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (75011524941293846971104810035073599392220778667955276345524598808501139612016417558843595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (368829053798333499822452431812327659981117859661912880623711505184806633890265491895648291313834626082820775955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1964477460982508761 : Int) * (25009837236316329652574812875269090538567924324475915501479961187856287708111859447803321 : Int) * (368829053798333499822452431812327659981117859661912880623711505184806633890265491895648291313834626082820775955 : Int) = (49131261553584507228277672108202759655603429701063856357904574108918273254869576526054183293112045087395281 : Int) * 4916965147515526556889 * 75011524941293846971104810035073599392220778667955276345524598808501139612016417558843595 := rfl
  have hBridge23 : ((q11EdgeS004G014082P05LogY ^ 2) * q11EdgeS004G014082P05LogH1) = N3.frac (49131261553584507228277672108202759655603429701063856357904574108918273254869576526054183293112045087395281) (368829053798333499822452431812327659981117859661912880623711505184806633890265491895648291313834626082820775955) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (368829053798333499822452431812327659981117859661912880623711505184806633890265491895648291313834626082820775955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (368829053798333499822452431812327659981117859661912880623711505184806633890265491895648291313834626082820775955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 368829053798333499822452431812327659981117859661912880623711505184806633890265491895648291313834626082820775955 + (49131261553584507228277672108202759655603429701063856357904574108918273254869576526054183293112045087395281 : Int) * 1) * (368829053798333499822452431812327659981117859661912880623711505184806633890265491895648291313834626082820775955 : Int) = (368878185059887084329680709484435862740773463091613944480069409758915552163520361472174345497127738127908171236 : Int) * 1 * 368829053798333499822452431812327659981117859661912880623711505184806633890265491895648291313834626082820775955 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G014082P05LogY ^ 2) * q11EdgeS004G014082P05LogH1)) = N3.frac (368878185059887084329680709484435862740773463091613944480069409758915552163520361472174345497127738127908171236) (368829053798333499822452431812327659981117859661912880623711505184806633890265491895648291313834626082820775955) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (368829053798333499822452431812327659981117859661912880623711505184806633890265491895648291313834626082820775955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (368829053798333499822452431812327659981117859661912880623711505184806633890265491895648291313834626082820775955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (368878185059887084329680709484435862740773463091613944480069409758915552163520361472174345497127738127908171236 : Int) * 368829053798333499822452431812327659981117859661912880623711505184806633890265491895648291313834626082820775955 = (368878185059887084329680709484435862740773463091613944480069409758915552163520361472174345497127738127908171236 : Int) * 368829053798333499822452431812327659981117859661912880623711505184806633890265491895648291313834626082820775955 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G014082P05LogY ^ 2) * q11EdgeS004G014082P05LogH1)) = q11EdgeS004G014082P05LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G014082P05LogY ^ 2) 0 5 q11EdgeS004G014082P05LogH1 q11EdgeS004G014082P05LogH0 q11EdgeS004G014082P05LogH1_exact hBridge32
theorem q11EdgeS004G014082P05LogP0_exact : (q11EdgeS004G014082P05LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G014082P05LogP0 := by
  have hBridge1 : q11EdgeS004G014082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G014082P05LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G014082P05LogP1_exact : (q11EdgeS004G014082P05LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G014082P05LogP1 := by
  have hBridge1 : q11EdgeS004G014082P05LogP1 = N3.frac (1964477460982508761) (4916965147515526556889) := rfl
  have hBridge2 : q11EdgeS004G014082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G014082P05LogY = N3.frac (1401598181) (70121074917) := rfl
  have hInt4 : (70121074917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (70121074917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4916965147515526556889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1401598181 : Int) * (1401598181 : Int) * (4916965147515526556889 : Int) = (1964477460982508761 : Int) * 70121074917 * 70121074917 := rfl
  have hBridge8 : (q11EdgeS004G014082P05LogY * q11EdgeS004G014082P05LogY) = N3.frac (1964477460982508761) (4916965147515526556889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G014082P05LogY ^ 2) = (q11EdgeS004G014082P05LogY * q11EdgeS004G014082P05LogY) := pow_two q11EdgeS004G014082P05LogY
  have hBridge10 : (q11EdgeS004G014082P05LogY ^ 2) = N3.frac (1964477460982508761) (4916965147515526556889) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4916965147515526556889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4916965147515526556889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (1964477460982508761 : Int) * (4916965147515526556889 : Int) = (1964477460982508761 : Int) * 1 * 4916965147515526556889 := rfl
  have hBridge15 : (q11EdgeS004G014082P05LogP0 * (q11EdgeS004G014082P05LogY ^ 2)) = N3.frac (1964477460982508761) (4916965147515526556889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4916965147515526556889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4916965147515526556889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1964477460982508761 : Int) * 4916965147515526556889 = (1964477460982508761 : Int) * 4916965147515526556889 := rfl
  have hBridge19 : (q11EdgeS004G014082P05LogP0 * (q11EdgeS004G014082P05LogY ^ 2)) = q11EdgeS004G014082P05LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G014082P05LogY ^ 2) 0 q11EdgeS004G014082P05LogP0 q11EdgeS004G014082P05LogP1 q11EdgeS004G014082P05LogP0_exact hBridge19
theorem q11EdgeS004G014082P05LogP2_exact : (q11EdgeS004G014082P05LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G014082P05LogP2 := by
  have hBridge1 : q11EdgeS004G014082P05LogP2 = N3.frac (3859171694708284231439377585441755121) (24176546261882383834418019126223827353358321) := rfl
  have hBridge2 : q11EdgeS004G014082P05LogP1 = N3.frac (1964477460982508761) (4916965147515526556889) := rfl
  have hBridge3 : q11EdgeS004G014082P05LogY = N3.frac (1401598181) (70121074917) := rfl
  have hInt4 : (70121074917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (70121074917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4916965147515526556889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1401598181 : Int) * (1401598181 : Int) * (4916965147515526556889 : Int) = (1964477460982508761 : Int) * 70121074917 * 70121074917 := rfl
  have hBridge8 : (q11EdgeS004G014082P05LogY * q11EdgeS004G014082P05LogY) = N3.frac (1964477460982508761) (4916965147515526556889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G014082P05LogY ^ 2) = (q11EdgeS004G014082P05LogY * q11EdgeS004G014082P05LogY) := pow_two q11EdgeS004G014082P05LogY
  have hBridge10 : (q11EdgeS004G014082P05LogY ^ 2) = N3.frac (1964477460982508761) (4916965147515526556889) := hBridge9.trans hBridge8
  have hInt11 : (4916965147515526556889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4916965147515526556889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (24176546261882383834418019126223827353358321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1964477460982508761 : Int) * (1964477460982508761 : Int) * (24176546261882383834418019126223827353358321 : Int) = (3859171694708284231439377585441755121 : Int) * 4916965147515526556889 * 4916965147515526556889 := rfl
  have hBridge15 : (q11EdgeS004G014082P05LogP1 * (q11EdgeS004G014082P05LogY ^ 2)) = N3.frac (3859171694708284231439377585441755121) (24176546261882383834418019126223827353358321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (24176546261882383834418019126223827353358321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (24176546261882383834418019126223827353358321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3859171694708284231439377585441755121 : Int) * 24176546261882383834418019126223827353358321 = (3859171694708284231439377585441755121 : Int) * 24176546261882383834418019126223827353358321 := rfl
  have hBridge19 : (q11EdgeS004G014082P05LogP1 * (q11EdgeS004G014082P05LogY ^ 2)) = q11EdgeS004G014082P05LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G014082P05LogY ^ 2) 1 q11EdgeS004G014082P05LogP1 q11EdgeS004G014082P05LogP2 q11EdgeS004G014082P05LogP1_exact hBridge19
theorem q11EdgeS004G014082P05LogP3_exact : (q11EdgeS004G014082P05LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G014082P05LogP3 := by
  have hBridge1 : q11EdgeS004G014082P05LogP3 = N3.frac (7581255812316095648190187219696892196127623121599115081) (118875235356972467578965468114462987710690035763266579776208023369) := rfl
  have hBridge2 : q11EdgeS004G014082P05LogP2 = N3.frac (3859171694708284231439377585441755121) (24176546261882383834418019126223827353358321) := rfl
  have hBridge3 : q11EdgeS004G014082P05LogY = N3.frac (1401598181) (70121074917) := rfl
  have hInt4 : (70121074917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (70121074917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4916965147515526556889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1401598181 : Int) * (1401598181 : Int) * (4916965147515526556889 : Int) = (1964477460982508761 : Int) * 70121074917 * 70121074917 := rfl
  have hBridge8 : (q11EdgeS004G014082P05LogY * q11EdgeS004G014082P05LogY) = N3.frac (1964477460982508761) (4916965147515526556889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G014082P05LogY ^ 2) = (q11EdgeS004G014082P05LogY * q11EdgeS004G014082P05LogY) := pow_two q11EdgeS004G014082P05LogY
  have hBridge10 : (q11EdgeS004G014082P05LogY ^ 2) = N3.frac (1964477460982508761) (4916965147515526556889) := hBridge9.trans hBridge8
  have hInt11 : (24176546261882383834418019126223827353358321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4916965147515526556889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (118875235356972467578965468114462987710690035763266579776208023369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3859171694708284231439377585441755121 : Int) * (1964477460982508761 : Int) * (118875235356972467578965468114462987710690035763266579776208023369 : Int) = (7581255812316095648190187219696892196127623121599115081 : Int) * 24176546261882383834418019126223827353358321 * 4916965147515526556889 := rfl
  have hBridge15 : (q11EdgeS004G014082P05LogP2 * (q11EdgeS004G014082P05LogY ^ 2)) = N3.frac (7581255812316095648190187219696892196127623121599115081) (118875235356972467578965468114462987710690035763266579776208023369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (118875235356972467578965468114462987710690035763266579776208023369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (118875235356972467578965468114462987710690035763266579776208023369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7581255812316095648190187219696892196127623121599115081 : Int) * 118875235356972467578965468114462987710690035763266579776208023369 = (7581255812316095648190187219696892196127623121599115081 : Int) * 118875235356972467578965468114462987710690035763266579776208023369 := rfl
  have hBridge19 : (q11EdgeS004G014082P05LogP2 * (q11EdgeS004G014082P05LogY ^ 2)) = q11EdgeS004G014082P05LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G014082P05LogY ^ 2) 2 q11EdgeS004G014082P05LogP2 q11EdgeS004G014082P05LogP3 q11EdgeS004G014082P05LogP2_exact hBridge19
theorem q11EdgeS004G014082P05LogP4_exact : (q11EdgeS004G014082P05LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G014082P05LogP4 := by
  have hBridge1 : q11EdgeS004G014082P05LogP4 = N3.frac (14893206169237610551056448261935445488925043252924220723647873156929724641) (584505389152939067307310208065508566692629444165885270224867003702606282691037019939041) := rfl
  have hBridge2 : q11EdgeS004G014082P05LogP3 = N3.frac (7581255812316095648190187219696892196127623121599115081) (118875235356972467578965468114462987710690035763266579776208023369) := rfl
  have hBridge3 : q11EdgeS004G014082P05LogY = N3.frac (1401598181) (70121074917) := rfl
  have hInt4 : (70121074917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (70121074917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4916965147515526556889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1401598181 : Int) * (1401598181 : Int) * (4916965147515526556889 : Int) = (1964477460982508761 : Int) * 70121074917 * 70121074917 := rfl
  have hBridge8 : (q11EdgeS004G014082P05LogY * q11EdgeS004G014082P05LogY) = N3.frac (1964477460982508761) (4916965147515526556889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G014082P05LogY ^ 2) = (q11EdgeS004G014082P05LogY * q11EdgeS004G014082P05LogY) := pow_two q11EdgeS004G014082P05LogY
  have hBridge10 : (q11EdgeS004G014082P05LogY ^ 2) = N3.frac (1964477460982508761) (4916965147515526556889) := hBridge9.trans hBridge8
  have hInt11 : (118875235356972467578965468114462987710690035763266579776208023369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4916965147515526556889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (584505389152939067307310208065508566692629444165885270224867003702606282691037019939041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7581255812316095648190187219696892196127623121599115081 : Int) * (1964477460982508761 : Int) * (584505389152939067307310208065508566692629444165885270224867003702606282691037019939041 : Int) = (14893206169237610551056448261935445488925043252924220723647873156929724641 : Int) * 118875235356972467578965468114462987710690035763266579776208023369 * 4916965147515526556889 := rfl
  have hBridge15 : (q11EdgeS004G014082P05LogP3 * (q11EdgeS004G014082P05LogY ^ 2)) = N3.frac (14893206169237610551056448261935445488925043252924220723647873156929724641) (584505389152939067307310208065508566692629444165885270224867003702606282691037019939041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (584505389152939067307310208065508566692629444165885270224867003702606282691037019939041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (584505389152939067307310208065508566692629444165885270224867003702606282691037019939041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (14893206169237610551056448261935445488925043252924220723647873156929724641 : Int) * 584505389152939067307310208065508566692629444165885270224867003702606282691037019939041 = (14893206169237610551056448261935445488925043252924220723647873156929724641 : Int) * 584505389152939067307310208065508566692629444165885270224867003702606282691037019939041 := rfl
  have hBridge19 : (q11EdgeS004G014082P05LogP3 * (q11EdgeS004G014082P05LogY ^ 2)) = q11EdgeS004G014082P05LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G014082P05LogY ^ 2) 3 q11EdgeS004G014082P05LogP3 q11EdgeS004G014082P05LogP4 q11EdgeS004G014082P05LogP3_exact hBridge19
theorem q11EdgeS004G014082P05LogP5_exact : (q11EdgeS004G014082P05LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G014082P05LogP5 := by
  have hBridge1 : q11EdgeS004G014082P05LogP5 = N3.frac (29257367841232936852463772855347356860946725109201494167973121523809282116951274181100079801) (2873992627000001297317811156979176571281437867495425043821128611829662082261809027758298373874036047398603449) := rfl
  have hBridge2 : q11EdgeS004G014082P05LogP4 = N3.frac (14893206169237610551056448261935445488925043252924220723647873156929724641) (584505389152939067307310208065508566692629444165885270224867003702606282691037019939041) := rfl
  have hBridge3 : q11EdgeS004G014082P05LogY = N3.frac (1401598181) (70121074917) := rfl
  have hInt4 : (70121074917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (70121074917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4916965147515526556889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1401598181 : Int) * (1401598181 : Int) * (4916965147515526556889 : Int) = (1964477460982508761 : Int) * 70121074917 * 70121074917 := rfl
  have hBridge8 : (q11EdgeS004G014082P05LogY * q11EdgeS004G014082P05LogY) = N3.frac (1964477460982508761) (4916965147515526556889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G014082P05LogY ^ 2) = (q11EdgeS004G014082P05LogY * q11EdgeS004G014082P05LogY) := pow_two q11EdgeS004G014082P05LogY
  have hBridge10 : (q11EdgeS004G014082P05LogY ^ 2) = N3.frac (1964477460982508761) (4916965147515526556889) := hBridge9.trans hBridge8
  have hInt11 : (584505389152939067307310208065508566692629444165885270224867003702606282691037019939041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4916965147515526556889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2873992627000001297317811156979176571281437867495425043821128611829662082261809027758298373874036047398603449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14893206169237610551056448261935445488925043252924220723647873156929724641 : Int) * (1964477460982508761 : Int) * (2873992627000001297317811156979176571281437867495425043821128611829662082261809027758298373874036047398603449 : Int) = (29257367841232936852463772855347356860946725109201494167973121523809282116951274181100079801 : Int) * 584505389152939067307310208065508566692629444165885270224867003702606282691037019939041 * 4916965147515526556889 := rfl
  have hBridge15 : (q11EdgeS004G014082P05LogP4 * (q11EdgeS004G014082P05LogY ^ 2)) = N3.frac (29257367841232936852463772855347356860946725109201494167973121523809282116951274181100079801) (2873992627000001297317811156979176571281437867495425043821128611829662082261809027758298373874036047398603449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2873992627000001297317811156979176571281437867495425043821128611829662082261809027758298373874036047398603449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2873992627000001297317811156979176571281437867495425043821128611829662082261809027758298373874036047398603449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (29257367841232936852463772855347356860946725109201494167973121523809282116951274181100079801 : Int) * 2873992627000001297317811156979176571281437867495425043821128611829662082261809027758298373874036047398603449 = (29257367841232936852463772855347356860946725109201494167973121523809282116951274181100079801 : Int) * 2873992627000001297317811156979176571281437867495425043821128611829662082261809027758298373874036047398603449 := rfl
  have hBridge19 : (q11EdgeS004G014082P05LogP4 * (q11EdgeS004G014082P05LogY ^ 2)) = q11EdgeS004G014082P05LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G014082P05LogY ^ 2) 4 q11EdgeS004G014082P05LogP4 q11EdgeS004G014082P05LogP5 q11EdgeS004G014082P05LogP4_exact hBridge19
theorem q11EdgeS004G014082P05LogP6_exact : (q11EdgeS004G014082P05LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G014082P05LogP6 := by
  have hBridge1 : q11EdgeS004G014082P05LogP6 = N3.frac (57475439691776583284079444740195144289398959551915990065353800853688185567192151820076318266309714482281636561) (14131321581175597071388144767399141382281175502584105264846536169371628736515351806486297333906102800061382610916264844410050110161) := rfl
  have hBridge2 : q11EdgeS004G014082P05LogP5 = N3.frac (29257367841232936852463772855347356860946725109201494167973121523809282116951274181100079801) (2873992627000001297317811156979176571281437867495425043821128611829662082261809027758298373874036047398603449) := rfl
  have hBridge3 : q11EdgeS004G014082P05LogY = N3.frac (1401598181) (70121074917) := rfl
  have hInt4 : (70121074917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (70121074917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4916965147515526556889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1401598181 : Int) * (1401598181 : Int) * (4916965147515526556889 : Int) = (1964477460982508761 : Int) * 70121074917 * 70121074917 := rfl
  have hBridge8 : (q11EdgeS004G014082P05LogY * q11EdgeS004G014082P05LogY) = N3.frac (1964477460982508761) (4916965147515526556889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G014082P05LogY ^ 2) = (q11EdgeS004G014082P05LogY * q11EdgeS004G014082P05LogY) := pow_two q11EdgeS004G014082P05LogY
  have hBridge10 : (q11EdgeS004G014082P05LogY ^ 2) = N3.frac (1964477460982508761) (4916965147515526556889) := hBridge9.trans hBridge8
  have hInt11 : (2873992627000001297317811156979176571281437867495425043821128611829662082261809027758298373874036047398603449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4916965147515526556889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (14131321581175597071388144767399141382281175502584105264846536169371628736515351806486297333906102800061382610916264844410050110161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (29257367841232936852463772855347356860946725109201494167973121523809282116951274181100079801 : Int) * (1964477460982508761 : Int) * (14131321581175597071388144767399141382281175502584105264846536169371628736515351806486297333906102800061382610916264844410050110161 : Int) = (57475439691776583284079444740195144289398959551915990065353800853688185567192151820076318266309714482281636561 : Int) * 2873992627000001297317811156979176571281437867495425043821128611829662082261809027758298373874036047398603449 * 4916965147515526556889 := rfl
  have hBridge15 : (q11EdgeS004G014082P05LogP5 * (q11EdgeS004G014082P05LogY ^ 2)) = N3.frac (57475439691776583284079444740195144289398959551915990065353800853688185567192151820076318266309714482281636561) (14131321581175597071388144767399141382281175502584105264846536169371628736515351806486297333906102800061382610916264844410050110161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (14131321581175597071388144767399141382281175502584105264846536169371628736515351806486297333906102800061382610916264844410050110161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (14131321581175597071388144767399141382281175502584105264846536169371628736515351806486297333906102800061382610916264844410050110161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (57475439691776583284079444740195144289398959551915990065353800853688185567192151820076318266309714482281636561 : Int) * 14131321581175597071388144767399141382281175502584105264846536169371628736515351806486297333906102800061382610916264844410050110161 = (57475439691776583284079444740195144289398959551915990065353800853688185567192151820076318266309714482281636561 : Int) * 14131321581175597071388144767399141382281175502584105264846536169371628736515351806486297333906102800061382610916264844410050110161 := rfl
  have hBridge19 : (q11EdgeS004G014082P05LogP5 * (q11EdgeS004G014082P05LogY ^ 2)) = q11EdgeS004G014082P05LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G014082P05LogY ^ 2) 5 q11EdgeS004G014082P05LogP5 q11EdgeS004G014082P05LogP6 q11EdgeS004G014082P05LogP5_exact hBridge19
def q11EdgeS004G014082P05LogPositive : QI := ⟨((806083885499 : Rat) / 1099511627776), ((806083885501 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G014082P05LogPositive_exact : logPos q11EdgeS004G014082P05LogArgument q11EdgeS004G014082P05LogK = q11EdgeS004G014082P05LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G014082P05LogArgument q11EdgeS004G014082P05LogK q11EdgeS004G014082P05LogDown q11EdgeS004G014082P05LogUp q11EdgeS004G014082P05LogY q11EdgeS004G014082P05LogH0 q11EdgeS004G014082P05LogP6 q11EdgeS004G014082P05LogPositive
    q11EdgeS004G014082P05LogDown_exact q11EdgeS004G014082P05LogUp_exact q11EdgeS004G014082P05LogY_exact q11EdgeS004G014082P05LogH0_exact q11EdgeS004G014082P05LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G014082P05LogDown = N3.frac (35761336549) (34359738368) := rfl
  have hBridge5 : q11EdgeS004G014082P05LogUp = N3.frac (1144362769569) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G014082P05LogY = N3.frac (1401598181) (70121074917) := rfl
  have hBridge7 : q11EdgeS004G014082P05LogH0 = N3.frac (368878185059887084329680709484435862740773463091613944480069409758915552163520361472174345497127738127908171236) (368829053798333499822452431812327659981117859661912880623711505184806633890265491895648291313834626082820775955) := rfl
  have hBridge8 : q11EdgeS004G014082P05LogP6 = N3.frac (57475439691776583284079444740195144289398959551915990065353800853688185567192151820076318266309714482281636561) (14131321581175597071388144767399141382281175502584105264846536169371628736515351806486297333906102800061382610916264844410050110161) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (34359738368 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34359738367 rfl
  have hInt11 : (0 : Int) * 34359738368 < (35761336549 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 35761336548 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G014082P05LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (70121074917 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 70121074916 rfl
  have hInt15 : (0 : Int) * 70121074917 ≤ (1401598181 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1401598181 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS004G014082P05LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (70121074917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (368829053798333499822452431812327659981117859661912880623711505184806633890265491895648291313834626082820775955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25862689712959166750800993169781061929687268242759685393742552141658659905177897714234610181500438174102157877424627220735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1401598181 : Int) * (368878185059887084329680709484435862740773463091613944480069409758915552163520361472174345497127738127908171236 : Int) * (25862689712959166750800993169781061929687268242759685393742552141658659905177897714234610181500438174102157877424627220735 : Int) = (517018993190519113461874086724174753028633760402276740937500275471839686445000753195862044763639778484720438139414121716 : Int) * 70121074917 * 368829053798333499822452431812327659981117859661912880623711505184806633890265491895648291313834626082820775955 := rfl
  have hBridge21 : (q11EdgeS004G014082P05LogY * q11EdgeS004G014082P05LogH0) = N3.frac (517018993190519113461874086724174753028633760402276740937500275471839686445000753195862044763639778484720438139414121716) (25862689712959166750800993169781061929687268242759685393742552141658659905177897714234610181500438174102157877424627220735) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (25862689712959166750800993169781061929687268242759685393742552141658659905177897714234610181500438174102157877424627220735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25862689712959166750800993169781061929687268242759685393742552141658659905177897714234610181500438174102157877424627220735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (517018993190519113461874086724174753028633760402276740937500275471839686445000753195862044763639778484720438139414121716 : Int) * (25862689712959166750800993169781061929687268242759685393742552141658659905177897714234610181500438174102157877424627220735 : Int) = (1034037986381038226923748173448349506057267520804553481875000550943679372890001506391724089527279556969440876278828243432 : Int) * 1 * 25862689712959166750800993169781061929687268242759685393742552141658659905177897714234610181500438174102157877424627220735 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS004G014082P05LogY * q11EdgeS004G014082P05LogH0)) = N3.frac (1034037986381038226923748173448349506057267520804553481875000550943679372890001506391724089527279556969440876278828243432) (25862689712959166750800993169781061929687268242759685393742552141658659905177897714234610181500438174102157877424627220735) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (70121074917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (14131321581175597071388144767399141382281175502584105264846536169371628736515351806486297333906102800061382610916264844410050110161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (990903459269832939175013896420436732108413243775525172369718089240458179447503037543236941884767198686607682258660469168690472442323583931637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1401598181 : Int) * (57475439691776583284079444740195144289398959551915990065353800853688185567192151820076318266309714482281636561 : Int) * (990903459269832939175013896420436732108413243775525172369718089240458179447503037543236941884767198686607682258660469168690472442323583931637 : Int) = (80557471724169259789360756007347531821054119291258026740413958397965608032166973268494806963236769400995298533600695541 : Int) * 70121074917 * 14131321581175597071388144767399141382281175502584105264846536169371628736515351806486297333906102800061382610916264844410050110161 := rfl
  have hBridge31 : (q11EdgeS004G014082P05LogY * q11EdgeS004G014082P05LogP6) = N3.frac (80557471724169259789360756007347531821054119291258026740413958397965608032166973268494806963236769400995298533600695541) (990903459269832939175013896420436732108413243775525172369718089240458179447503037543236941884767198686607682258660469168690472442323583931637) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (70121074917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (70121074917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (4916965147515526556889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (1401598181 : Int) * (1401598181 : Int) * (4916965147515526556889 : Int) = (1964477460982508761 : Int) * 70121074917 * 70121074917 := rfl
  have hBridge36 : (q11EdgeS004G014082P05LogY * q11EdgeS004G014082P05LogY) = N3.frac (1964477460982508761) (4916965147515526556889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS004G014082P05LogY ^ 2) = (q11EdgeS004G014082P05LogY * q11EdgeS004G014082P05LogY) := pow_two q11EdgeS004G014082P05LogY
  have hBridge38 : (q11EdgeS004G014082P05LogY ^ 2) = N3.frac (1964477460982508761) (4916965147515526556889) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (4916965147515526556889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4916965147515526556889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 4916965147515526556889 - (1964477460982508761 : Int) * 1) * (4916965147515526556889 : Int) = (4915000670054544048128 : Int) * 1 * 4916965147515526556889 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS004G014082P05LogY ^ 2)) = N3.frac (4915000670054544048128) (4916965147515526556889) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (990903459269832939175013896420436732108413243775525172369718089240458179447503037543236941884767198686607682258660469168690472442323583931637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (4916965147515526556889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (990507563132003127703260621527484232922549250551293926781213931309740369397202725877433127911095187008535802579291978235332462994313470541824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (4915000670054544048128 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (80557471724169259789360756007347531821054119291258026740413958397965608032166973268494806963236769400995298533600695541 : Int) * 4916965147515526556889 * (990507563132003127703260621527484232922549250551293926781213931309740369397202725877433127911095187008535802579291978235332462994313470541824 : Int) = (80557471724169259789360756007347531821054119291258026740413958397965608032166973268494806963236769400995298533600695541 : Int) * 990903459269832939175013896420436732108413243775525172369718089240458179447503037543236941884767198686607682258660469168690472442323583931637 * (4915000670054544048128 : Int) := rfl
  have hBridge49 : ((q11EdgeS004G014082P05LogY * q11EdgeS004G014082P05LogP6) / ((1 : Rat) - (q11EdgeS004G014082P05LogY ^ 2))) = N3.frac (80557471724169259789360756007347531821054119291258026740413958397965608032166973268494806963236769400995298533600695541) (990507563132003127703260621527484232922549250551293926781213931309740369397202725877433127911095187008535802579291978235332462994313470541824) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (990507563132003127703260621527484232922549250551293926781213931309740369397202725877433127911095187008535802579291978235332462994313470541824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (495253781566001563851630310763742116461274625275646963390606965654870184698601362938716563955547593504267901289645989117666231497156735270912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (80557471724169259789360756007347531821054119291258026740413958397965608032166973268494806963236769400995298533600695541 : Int) * (495253781566001563851630310763742116461274625275646963390606965654870184698601362938716563955547593504267901289645989117666231497156735270912 : Int) = (80557471724169259789360756007347531821054119291258026740413958397965608032166973268494806963236769400995298533600695541 : Int) * 1 * 990507563132003127703260621527484232922549250551293926781213931309740369397202725877433127911095187008535802579291978235332462994313470541824 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS004G014082P05LogY * q11EdgeS004G014082P05LogP6) / ((1 : Rat) - (q11EdgeS004G014082P05LogY ^ 2)))) = N3.frac (80557471724169259789360756007347531821054119291258026740413958397965608032166973268494806963236769400995298533600695541) (495253781566001563851630310763742116461274625275646963390606965654870184698601362938716563955547593504267901289645989117666231497156735270912) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge60 : (q11EdgeS004G014082P05LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS004G014082P05LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge61 : (q11EdgeS004G014082P05LogK : Rat) = N3.frac (1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS004G014082P05LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1144362769569 : Int) * 34359738368 - (35761336549 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 34359738368 := rfl
  have hBridge70 : (q11EdgeS004G014082P05LogUp - q11EdgeS004G014082P05LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1144362769568 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (35761336549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 34359738368 * (1144362769568 : Int) = (1 : Int) * 1099511627776 * (35761336549 : Int) := rfl
  have hBridge76 : ((q11EdgeS004G014082P05LogUp - q11EdgeS004G014082P05LogDown) / q11EdgeS004G014082P05LogDown) = N3.frac (1) (1144362769568) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (25862689712959166750800993169781061929687268242759685393742552141658659905177897714234610181500438174102157877424627220735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (495253781566001563851630310763742116461274625275646963390606965654870184698601362938716563955547593504267901289645989117666231497156735270912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (190672705902910602082877669644040714837590730731124080905383681777125021108961524731405877122885823499143141996513705810301499126405343079301120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((1034037986381038226923748173448349506057267520804553481875000550943679372890001506391724089527279556969440876278828243432 : Int) * 495253781566001563851630310763742116461274625275646963390606965654870184698601362938716563955547593504267901289645989117666231497156735270912 - (80557471724169259789360756007347531821054119291258026740413958397965608032166973268494806963236769400995298533600695541 : Int) * 25862689712959166750800993169781061929687268242759685393742552141658659905177897714234610181500438174102157877424627220735) * (190672705902910602082877669644040714837590730731124080905383681777125021108961524731405877122885823499143141996513705810301499126405343079301120 : Int) = (7623446093886981567450758176894970942617632794393429094716987219876105543330294331639752665552128271504896489359273280176925811110364794059659 : Int) * 25862689712959166750800993169781061929687268242759685393742552141658659905177897714234610181500438174102157877424627220735 * 495253781566001563851630310763742116461274625275646963390606965654870184698601362938716563955547593504267901289645989117666231497156735270912 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS004G014082P05LogY * q11EdgeS004G014082P05LogH0)) - ((2 : Rat) * ((q11EdgeS004G014082P05LogY * q11EdgeS004G014082P05LogP6) / ((1 : Rat) - (q11EdgeS004G014082P05LogY ^ 2))))) = N3.frac (7623446093886981567450758176894970942617632794393429094716987219876105543330294331639752665552128271504896489359273280176925811110364794059659) (190672705902910602082877669644040714837590730731124080905383681777125021108961524731405877122885823499143141996513705810301499126405343079301120) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS004G014082P05LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (190672705902910602082877669644040714837590730731124080905383681777125021108961524731405877122885823499143141996513705810301499126405343079301120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (18183966245928821762359396900562354549178193162071617212808960130417348967453148339405620300568182325281442832614298420934820091858419712000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((7623446093886981567450758176894970942617632794393429094716987219876105543330294331639752665552128271504896489359273280176925811110364794059659 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 190672705902910602082877669644040714837590730731124080905383681777125021108961524731405877122885823499143141996513705810301499126405343079301120) * (18183966245928821762359396900562354549178193162071617212808960130417348967453148339405620300568182325281442832614298420934820091858419712000000000000000000000 : Int) = (13331193408987532281635423719388971104056367122143938887255281179093600237488020163084422232244692990770366854836738068919034864004256774978994533952990074779 : Int) * 190672705902910602082877669644040714837590730731124080905383681777125021108961524731405877122885823499143141996513705810301499126405343079301120 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS004G014082P05LogY * q11EdgeS004G014082P05LogH0)) - ((2 : Rat) * ((q11EdgeS004G014082P05LogY * q11EdgeS004G014082P05LogP6) / ((1 : Rat) - (q11EdgeS004G014082P05LogY ^ 2))))) + ((q11EdgeS004G014082P05LogK : Rat) * L2.lo)) = N3.frac (13331193408987532281635423719388971104056367122143938887255281179093600237488020163084422232244692990770366854836738068919034864004256774978994533952990074779) (18183966245928821762359396900562354549178193162071617212808960130417348967453148339405620300568182325281442832614298420934820091858419712000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (25862689712959166750800993169781061929687268242759685393742552141658659905177897714234610181500438174102157877424627220735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (495253781566001563851630310763742116461274625275646963390606965654870184698601362938716563955547593504267901289645989117666231497156735270912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (190672705902910602082877669644040714837590730731124080905383681777125021108961524731405877122885823499143141996513705810301499126405343079301120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((1034037986381038226923748173448349506057267520804553481875000550943679372890001506391724089527279556969440876278828243432 : Int) * 495253781566001563851630310763742116461274625275646963390606965654870184698601362938716563955547593504267901289645989117666231497156735270912 + (80557471724169259789360756007347531821054119291258026740413958397965608032166973268494806963236769400995298533600695541 : Int) * 25862689712959166750800993169781061929687268242759685393742552141658659905177897714234610181500438174102157877424627220735) * (190672705902910602082877669644040714837590730731124080905383681777125021108961524731405877122885823499143141996513705810301499126405343079301120 : Int) = (7623446093886981567512787430122581272655440576519086694219198891730374223920413079606186183736896840921637490720965592615692190981237329626229 : Int) * 25862689712959166750800993169781061929687268242759685393742552141658659905177897714234610181500438174102157877424627220735 * 495253781566001563851630310763742116461274625275646963390606965654870184698601362938716563955547593504267901289645989117666231497156735270912 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS004G014082P05LogY * q11EdgeS004G014082P05LogH0)) + ((2 : Rat) * ((q11EdgeS004G014082P05LogY * q11EdgeS004G014082P05LogP6) / ((1 : Rat) - (q11EdgeS004G014082P05LogY ^ 2))))) = N3.frac (7623446093886981567512787430122581272655440576519086694219198891730374223920413079606186183736896840921637490720965592615692190981237329626229) (190672705902910602082877669644040714837590730731124080905383681777125021108961524731405877122885823499143141996513705810301499126405343079301120) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (190672705902910602082877669644040714837590730731124080905383681777125021108961524731405877122885823499143141996513705810301499126405343079301120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1144362769568 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (190672705902910602082877669644040714837590730731124080905383681777125021108961524731405877122885823499143141996513705810301499126405343079301120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((7623446093886981567512787430122581272655440576519086694219198891730374223920413079606186183736896840921637490720965592615692190981237329626229 : Int) * 1144362769568 + (1 : Int) * 190672705902910602082877669644040714837590730731124080905383681777125021108961524731405877122885823499143141996513705810301499126405343079301120) * (190672705902910602082877669644040714837590730731124080905383681777125021108961524731405877122885823499143141996513705810301499126405343079301120 : Int) = (7623446094053600677268420302989732543858234131221322897134547248060433940658411134838074481353903047522916999972123675985543516908309626750069 : Int) * 190672705902910602082877669644040714837590730731124080905383681777125021108961524731405877122885823499143141996513705810301499126405343079301120 * 1144362769568 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS004G014082P05LogY * q11EdgeS004G014082P05LogH0)) + ((2 : Rat) * ((q11EdgeS004G014082P05LogY * q11EdgeS004G014082P05LogP6) / ((1 : Rat) - (q11EdgeS004G014082P05LogY ^ 2))))) + ((q11EdgeS004G014082P05LogUp - q11EdgeS004G014082P05LogDown) / q11EdgeS004G014082P05LogDown)) = N3.frac (7623446094053600677268420302989732543858234131221322897134547248060433940658411134838074481353903047522916999972123675985543516908309626750069) (190672705902910602082877669644040714837590730731124080905383681777125021108961524731405877122885823499143141996513705810301499126405343079301120) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS004G014082P05LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (190672705902910602082877669644040714837590730731124080905383681777125021108961524731405877122885823499143141996513705810301499126405343079301120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (18183966245928821762359396900562354549178193162071617212808960130417348967453148339405620300568182325281442832614298420934820091858419712000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((7623446094053600677268420302989732543858234131221322897134547248060433940658411134838074481353903047522916999972123675985543516908309626750069 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 190672705902910602082877669644040714837590730731124080905383681777125021108961524731405877122885823499143141996513705810301499126405343079301120) * (18183966245928821762359396900562354549178193162071617212808960130417348967453148339405620300568182325281442832614298420934820091858419712000000000000000000000 : Int) = (13331193409003422318219165368253495201815945732227703394287213128605648241469944266342120943345341517987223466826306418691274629914830594950146982523852400741 : Int) * 190672705902910602082877669644040714837590730731124080905383681777125021108961524731405877122885823499143141996513705810301499126405343079301120 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS004G014082P05LogY * q11EdgeS004G014082P05LogH0)) + ((2 : Rat) * ((q11EdgeS004G014082P05LogY * q11EdgeS004G014082P05LogP6) / ((1 : Rat) - (q11EdgeS004G014082P05LogY ^ 2))))) + ((q11EdgeS004G014082P05LogUp - q11EdgeS004G014082P05LogDown) / q11EdgeS004G014082P05LogDown)) + ((q11EdgeS004G014082P05LogK : Rat) * L2.hi)) = N3.frac (13331193409003422318219165368253495201815945732227703394287213128605648241469944266342120943345341517987223466826306418691274629914830594950146982523852400741) (18183966245928821762359396900562354549178193162071617212808960130417348967453148339405620300568182325281442832614298420934820091858419712000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (18183966245928821762359396900562354549178193162071617212808960130417348967453148339405620300568182325281442832614298420934820091858419712000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (806083885499 : Int) * 18183966245928821762359396900562354549178193162071617212808960130417348967453148339405620300568182325281442832614298420934820091858419712000000000000000000000 ≤ (13331193408987532281635423719388971104056367122143938887255281179093600237488020163084422232244692990770366854836738068919034864004256774978994533952990074779 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11594890676620525809247377593247669522488621890665016149186545221043723143960049403573258484581667551641021712274872604448098803337871946458616982630253461504 rfl
  have hInt114 : (13331193408987532281635423719388971104056367122143938887255281179093600237488020163084422232244692990770366854836738068919034864004256774978994533952990074779 : Int) * 1099511627776 < ((806083885499 : Int)+1) * 18183966245928821762359396900562354549178193162071617212808960130417348967453148339405620300568182325281442832614298420934820091858419712000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6589075569308295953112019307314685026689571271406601063622414909373625823493098935832361815986514773640421120339425816486721288520547765541383017369746538495 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS004G014082P05LogY * q11EdgeS004G014082P05LogH0)) - ((2 : Rat) * ((q11EdgeS004G014082P05LogY * q11EdgeS004G014082P05LogP6) / ((1 : Rat) - (q11EdgeS004G014082P05LogY ^ 2))))) + ((q11EdgeS004G014082P05LogK : Rat) * L2.lo))) = N3.frac (806083885499) 1099511627776 := root129_rdn_cert (806083885499 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (18183966245928821762359396900562354549178193162071617212808960130417348967453148339405620300568182325281442832614298420934820091858419712000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((806083885501 : Int)-1) * 18183966245928821762359396900562354549178193162071617212808960130417348967453148339405620300568182325281442832614298420934820091858419712000000000000000000000 < (13331193409003422318219165368253495201815945732227703394287213128605648241469944266342120943345341517987223466826306418691274629914830594950146982523852400741 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10882204420301674526567093519897347242341949565127095154430534872243474629868315310218860913476537620998313069346038057205494358171658325255577885102378582015 rfl
  have hInt118 : (13331193409003422318219165368253495201815945732227703394287213128605648241469944266342120943345341517987223466826306418691274629914830594950146982523852400741 : Int) * 1099511627776 ≤ (806083885501 : Int) * 18183966245928821762359396900562354549178193162071617212808960130417348967453148339405620300568182325281442832614298420934820091858419712000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7301761825627147235792303380665007306836243596944522058378425258173874337584833029186759387091644704283129763268260363729325733686761386744422114897621417984 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS004G014082P05LogY * q11EdgeS004G014082P05LogH0)) + ((2 : Rat) * ((q11EdgeS004G014082P05LogY * q11EdgeS004G014082P05LogP6) / ((1 : Rat) - (q11EdgeS004G014082P05LogY ^ 2))))) + ((q11EdgeS004G014082P05LogUp - q11EdgeS004G014082P05LogDown) / q11EdgeS004G014082P05LogDown)) + ((q11EdgeS004G014082P05LogK : Rat) * L2.hi))) = N3.frac (806083885501) 1099511627776 := root129_rup_cert (806083885501 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS004G014082P05LogPositive.lo = N3.frac (806083885499) (1099511627776) := rfl
  have hBridge121 : q11EdgeS004G014082P05LogPositive.hi = N3.frac (806083885501) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (806083885499 : Int) * 1099511627776 = (806083885499 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS004G014082P05LogY * q11EdgeS004G014082P05LogH0)) - ((2 : Rat) * ((q11EdgeS004G014082P05LogY * q11EdgeS004G014082P05LogP6) / ((1 : Rat) - (q11EdgeS004G014082P05LogY ^ 2))))) + ((q11EdgeS004G014082P05LogK : Rat) * L2.lo))) = q11EdgeS004G014082P05LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (806083885501 : Int) * 1099511627776 = (806083885501 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS004G014082P05LogY * q11EdgeS004G014082P05LogH0)) + ((2 : Rat) * ((q11EdgeS004G014082P05LogY * q11EdgeS004G014082P05LogP6) / ((1 : Rat) - (q11EdgeS004G014082P05LogY ^ 2))))) + ((q11EdgeS004G014082P05LogUp - q11EdgeS004G014082P05LogDown) / q11EdgeS004G014082P05LogDown)) + ((q11EdgeS004G014082P05LogK : Rat) * L2.hi))) = q11EdgeS004G014082P05LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS004G014082P05LogValue : QI := ⟨((806083885499 : Rat) / 1099511627776), ((806083885501 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G014082P05LogValue_exact : logI q11EdgeS004G014082P05LogArgument = q11EdgeS004G014082P05LogValue := by
  refine q11LogI082_exact q11EdgeS004G014082P05LogArgument q11EdgeS004G014082P05LogK q11EdgeS004G014082P05LogPositive q11EdgeS004G014082P05LogValue q11EdgeS004G014082P05LogK_exact q11EdgeS004G014082P05LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G014082P05LogArgument = N3.frac (16340797403706591700900981093461873996066889) (7850175324768840498039548798926698006250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (7850175324768840498039548798926698006250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7850175324768840498039548798926698006249999 rfl
  have hInt7 : (0 : Int) * 7850175324768840498039548798926698006250000 < (16340797403706591700900981093461873996066889 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16340797403706591700900981093461873996066888 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G014082P05LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G014082P05LogPositive.lo = N3.frac (806083885499) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G014082P05LogPositive.hi = N3.frac (806083885501) (1099511627776) := rfl
  have hBridge11 : q11EdgeS004G014082P05LogValue.lo = N3.frac (806083885499) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G014082P05LogValue.hi = N3.frac (806083885501) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (806083885499 : Int) * 1099511627776 = (806083885499 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G014082P05LogPositive.lo = q11EdgeS004G014082P05LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (806083885501 : Int) * 1099511627776 = (806083885501 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS004G014082P05LogPositive.hi = q11EdgeS004G014082P05LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G014082P05AtanMagnitude : Rat := ((3519077792789606066333 : Rat) / 1989193025325000000000)
def q11EdgeS004G014082P05AtanReduced : Rat := ((1989193025325000000000 : Rat) / 3519077792789606066333)
def q11EdgeS004G014082P05AtanRatio : Rat := ((459308257860393933667 : Rat) / 9027348610904212132666)
def q11EdgeS004G014082P05AtanDown : Rat := ((55942757061 : Rat) / 1099511627776)
def q11EdgeS004G014082P05AtanUp : Rat := ((27971378531 : Rat) / 549755813888)
def q11EdgeS004G014082P05AtanIndex : Nat := 2
theorem q11EdgeS004G014082P05AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G014082P05AtanArgument = q11EdgeS004G014082P05AtanMagnitude := by
  have hBridge1 : q11EdgeS004G014082P05AtanArgument = N3.frac (3519077792789606066333) (1989193025325000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1989193025325000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1989193025324999999999 rfl
  have hInt5 : (0 : Int) * 1989193025325000000000 ≤ (3519077792789606066333 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3519077792789606066333 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G014082P05AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G014082P05AtanMagnitude = N3.frac (3519077792789606066333) (1989193025325000000000) := rfl
  have hInt8 : (1989193025325000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1989193025325000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3519077792789606066333 : Int) * 1989193025325000000000 = (3519077792789606066333 : Int) * 1989193025325000000000 := rfl
  have hBridge11 : q11EdgeS004G014082P05AtanArgument = q11EdgeS004G014082P05AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G014082P05AtanReduced_exact : q11AtanPArg082 q11EdgeS004G014082P05AtanMagnitude = q11EdgeS004G014082P05AtanReduced := by
  have hBridge1 : q11EdgeS004G014082P05AtanMagnitude = N3.frac (3519077792789606066333) (1989193025325000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1989193025325000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1989193025324999999999 rfl
  have hInt5 : (1 : Int) * 1989193025325000000000 < (3519077792789606066333 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1529884767464606066332 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G014082P05AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1989193025325000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3519077792789606066333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3519077792789606066333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1989193025325000000000 * (3519077792789606066333 : Int) = (1989193025325000000000 : Int) * 1 * (3519077792789606066333 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G014082P05AtanMagnitude) = N3.frac (1989193025325000000000) (3519077792789606066333) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G014082P05AtanReduced = N3.frac (1989193025325000000000) (3519077792789606066333) := rfl
  have hInt14 : (3519077792789606066333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3519077792789606066333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1989193025325000000000 : Int) * 3519077792789606066333 = (1989193025325000000000 : Int) * 3519077792789606066333 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G014082P05AtanMagnitude) = q11EdgeS004G014082P05AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G014082P05AtanIndex_exact : atIdx q11EdgeS004G014082P05AtanReduced = q11EdgeS004G014082P05AtanIndex := by
  have hBridge1 : q11EdgeS004G014082P05AtanReduced = N3.frac (1989193025325000000000) (3519077792789606066333) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (3519077792789606066333 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3519077792789606066332 rfl
  have hInt12 : (1 : Int) * 3519077792789606066333 ≤ (1989193025325000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12394466409810393933667 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G014082P05AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (3519077792789606066333 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3519077792789606066332 rfl
  have hInt24 : (3 : Int) * 3519077792789606066333 ≤ (1989193025325000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5356310824231181801001 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G014082P05AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (3519077792789606066333 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3519077792789606066332 rfl
  have hInt35 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt36 : (1989193025325000000000 : Int) * 8 < (5 : Int) * 3519077792789606066333 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1681844761348030331664 rfl
  have hBridge37 : q11EdgeS004G014082P05AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS004G014082P05AtanIndex]
theorem q11EdgeS004G014082P05AtanRatio_exact : (q11EdgeS004G014082P05AtanReduced - (q11EdgeS004G014082P05AtanIndex : Rat) / 4) / (1 + q11EdgeS004G014082P05AtanReduced * ((q11EdgeS004G014082P05AtanIndex : Rat) / 4)) = q11EdgeS004G014082P05AtanRatio := by
  have hBridge1 : q11EdgeS004G014082P05AtanReduced = N3.frac (1989193025325000000000) (3519077792789606066333) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS004G014082P05AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS004G014082P05AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G014082P05AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G014082P05AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (3519077792789606066333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7038155585579212132666 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1989193025325000000000 : Int) * 2 - (1 : Int) * 3519077792789606066333) * (7038155585579212132666 : Int) = (459308257860393933667 : Int) * 3519077792789606066333 * 2 := rfl
  have hBridge16 : (q11EdgeS004G014082P05AtanReduced - ((q11EdgeS004G014082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (459308257860393933667) (7038155585579212132666) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (3519077792789606066333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3519077792789606066333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1989193025325000000000 : Int) * (1 : Int) * (3519077792789606066333 : Int) = (994596512662500000000 : Int) * 3519077792789606066333 * 2 := rfl
  have hBridge22 : (q11EdgeS004G014082P05AtanReduced * ((q11EdgeS004G014082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (994596512662500000000) (3519077792789606066333) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (3519077792789606066333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3519077792789606066333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 3519077792789606066333 + (994596512662500000000 : Int) * 1) * (3519077792789606066333 : Int) = (4513674305452106066333 : Int) * 1 * 3519077792789606066333 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G014082P05AtanReduced * ((q11EdgeS004G014082P05AtanIndex : Rat) / (4 : Rat)))) = N3.frac (4513674305452106066333) (3519077792789606066333) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (7038155585579212132666 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (3519077792789606066333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9027348610904212132666 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4513674305452106066333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (459308257860393933667 : Int) * 3519077792789606066333 * (9027348610904212132666 : Int) = (459308257860393933667 : Int) * 7038155585579212132666 * (4513674305452106066333 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G014082P05AtanReduced - ((q11EdgeS004G014082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G014082P05AtanReduced * ((q11EdgeS004G014082P05AtanIndex : Rat) / (4 : Rat))))) = N3.frac (459308257860393933667) (9027348610904212132666) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G014082P05AtanRatio = N3.frac (459308257860393933667) (9027348610904212132666) := rfl
  have hInt35 : (9027348610904212132666 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (9027348610904212132666 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (459308257860393933667 : Int) * 9027348610904212132666 = (459308257860393933667 : Int) * 9027348610904212132666 := rfl
  have hBridge38 : ((q11EdgeS004G014082P05AtanReduced - ((q11EdgeS004G014082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G014082P05AtanReduced * ((q11EdgeS004G014082P05AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G014082P05AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G014082P05AtanDown_exact : rdn q11EdgeS004G014082P05AtanRatio = q11EdgeS004G014082P05AtanDown := by
  have hBridge1 : q11EdgeS004G014082P05AtanRatio = N3.frac (459308257860393933667) (9027348610904212132666) := rfl
  have hInt2 : 0 < (9027348610904212132666 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (55942757061 : Int) * 9027348610904212132666 ≤ (459308257860393933667 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6270326087456198479966 rfl
  have hInt4 : (459308257860393933667 : Int) * 1099511627776 < ((55942757061 : Int)+1) * 9027348610904212132666 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2757022523448013652699 rfl
  have hBridge5 : (rdn q11EdgeS004G014082P05AtanRatio) = N3.frac (55942757061) 1099511627776 := root129_rdn_cert (55942757061 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G014082P05AtanDown = N3.frac (55942757061) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (55942757061 : Int) * 1099511627776 = (55942757061 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G014082P05AtanRatio) = q11EdgeS004G014082P05AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G014082P05AtanUp_exact : rup q11EdgeS004G014082P05AtanRatio = q11EdgeS004G014082P05AtanUp := by
  have hBridge1 : q11EdgeS004G014082P05AtanRatio = N3.frac (459308257860393933667) (9027348610904212132666) := rfl
  have hInt2 : 0 < (9027348610904212132666 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((55942757062 : Int)-1) * 9027348610904212132666 < (459308257860393933667 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6270326087456198479965 rfl
  have hInt4 : (459308257860393933667 : Int) * 1099511627776 ≤ (55942757062 : Int) * 9027348610904212132666 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2757022523448013652700 rfl
  have hBridge5 : (rup q11EdgeS004G014082P05AtanRatio) = N3.frac (55942757062) 1099511627776 := root129_rup_cert (55942757062 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G014082P05AtanUp = N3.frac (27971378531) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (55942757062 : Int) * 549755813888 = (27971378531 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G014082P05AtanRatio) = q11EdgeS004G014082P05AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G014082P05AtanH0 : Rat := ((993309654527360810981119889149819781024979667973552084512580648727710770864349251415558175971047552911882439308894553742197 : Rat) / (385 * 2 ^ 400))
def q11EdgeS004G014082P05AtanH1 : Rat := ((821080049029847421508920403946913784703021791488641748813316352801516594862606317721850207825979209 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS004G014082P05AtanH2 : Rat := ((135796164715099691575901981816017101527536870854314572989033340656657963077 : Rat) / (385 * 2 ^ 240))
def q11EdgeS004G014082P05AtanH3 : Rat := ((16044217100125145661115621517766289912801883187735 : Rat) / (77 * 2 ^ 160))
def q11EdgeS004G014082P05AtanH4 : Rat := ((13270017687152646333548447 : Rat) / (99 * 2 ^ 80))
def q11EdgeS004G014082P05AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G014082P05AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G014082P05AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G014082P05AtanP1 : Rat := ((3129592067586065357721 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G014082P05AtanP2 : Rat := ((9794346509497623477877790202134643694313841 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G014082P05AtanP3 : Rat := ((30652309143313029782451434639652722616331198656414265199306516361 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G014082P05AtanP4 : Rat := ((95929223548108280627945175515558891185419327571066874010567988409990243059235804173281 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G014082P05AtanP5 : Rat := ((300219337065850062624846856143474684722906705798710159582286636258670174287478497631696479927532033935252601 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G014082P05AtanP6 : Rat := ((939564055817231565774432809561689712092702637250784226557859065251238550833695428402780093338644837108966889355666793957560682321 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G014082P05AtanH6_exact : hsum (-q11EdgeS004G014082P05AtanDown ^ 2) 6 0 = q11EdgeS004G014082P05AtanH6 := by
  have hBridge1 : q11EdgeS004G014082P05AtanDown = N3.frac (55942757061) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (55942757061 : Int) * (55942757061 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3129592067586065357721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G014082P05AtanDown * q11EdgeS004G014082P05AtanDown) = N3.frac (3129592067586065357721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G014082P05AtanDown ^ 2) = (q11EdgeS004G014082P05AtanDown * q11EdgeS004G014082P05AtanDown) := pow_two q11EdgeS004G014082P05AtanDown
  have hBridge8 : (q11EdgeS004G014082P05AtanDown ^ 2) = N3.frac (3129592067586065357721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G014082P05AtanDown ^ 2)) = N3.frac (-3129592067586065357721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3129592067586065357721) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G014082P05AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G014082P05AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G014082P05AtanH5_exact : hsum (-q11EdgeS004G014082P05AtanDown ^ 2) 5 1 = q11EdgeS004G014082P05AtanH5 := by
  have hBridge1 : q11EdgeS004G014082P05AtanDown = N3.frac (55942757061) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (55942757061 : Int) * (55942757061 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3129592067586065357721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G014082P05AtanDown * q11EdgeS004G014082P05AtanDown) = N3.frac (3129592067586065357721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G014082P05AtanDown ^ 2) = (q11EdgeS004G014082P05AtanDown * q11EdgeS004G014082P05AtanDown) := pow_two q11EdgeS004G014082P05AtanDown
  have hBridge8 : (q11EdgeS004G014082P05AtanDown ^ 2) = N3.frac (3129592067586065357721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G014082P05AtanDown ^ 2)) = N3.frac (-3129592067586065357721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3129592067586065357721) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G014082P05AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G014082P05AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-3129592067586065357721 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G014082P05AtanDown ^ 2)) * q11EdgeS004G014082P05AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G014082P05AtanDown ^ 2)) * q11EdgeS004G014082P05AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G014082P05AtanDown ^ 2)) * q11EdgeS004G014082P05AtanH6)) = q11EdgeS004G014082P05AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G014082P05AtanDown ^ 2) 5 0 q11EdgeS004G014082P05AtanH6 q11EdgeS004G014082P05AtanH5 q11EdgeS004G014082P05AtanH6_exact hBridge33
private theorem root158SharedFracBridge_cc1e227eeffd5304 : q11EdgeS004G014082P05AtanH4 = N3.frac (13270017687152646333548447) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G014082P05AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G014082P05AtanH4_exact : hsum (-q11EdgeS004G014082P05AtanDown ^ 2) 4 2 = q11EdgeS004G014082P05AtanH4 := by
  have hBridge1 : q11EdgeS004G014082P05AtanDown = N3.frac (55942757061) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (55942757061 : Int) * (55942757061 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3129592067586065357721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G014082P05AtanDown * q11EdgeS004G014082P05AtanDown) = N3.frac (3129592067586065357721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G014082P05AtanDown ^ 2) = (q11EdgeS004G014082P05AtanDown * q11EdgeS004G014082P05AtanDown) := pow_two q11EdgeS004G014082P05AtanDown
  have hBridge8 : (q11EdgeS004G014082P05AtanDown ^ 2) = N3.frac (3129592067586065357721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G014082P05AtanDown ^ 2)) = N3.frac (-3129592067586065357721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3129592067586065357721) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G014082P05AtanH4 = N3.frac (13270017687152646333548447) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_cc1e227eeffd5304
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G014082P05AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-3129592067586065357721 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-3129592067586065357721 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G014082P05AtanDown ^ 2)) * q11EdgeS004G014082P05AtanH5) = N3.frac (-3129592067586065357721) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-3129592067586065357721 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13270017687152646333548447 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G014082P05AtanDown ^ 2)) * q11EdgeS004G014082P05AtanH5)) = N3.frac (13270017687152646333548447) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13270017687152646333548447 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13270017687152646333548447 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G014082P05AtanDown ^ 2)) * q11EdgeS004G014082P05AtanH5)) = q11EdgeS004G014082P05AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G014082P05AtanDown ^ 2) 4 1 q11EdgeS004G014082P05AtanH5 q11EdgeS004G014082P05AtanH4 q11EdgeS004G014082P05AtanH5_exact hBridge33
private theorem root158SharedFracBridge_8aa52d8509fc341a : q11EdgeS004G014082P05AtanH3 = N3.frac (16044217100125145661115621517766289912801883187735) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G014082P05AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G014082P05AtanH3_exact : hsum (-q11EdgeS004G014082P05AtanDown ^ 2) 3 3 = q11EdgeS004G014082P05AtanH3 := by
  have hBridge1 : q11EdgeS004G014082P05AtanDown = N3.frac (55942757061) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (55942757061 : Int) * (55942757061 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3129592067586065357721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G014082P05AtanDown * q11EdgeS004G014082P05AtanDown) = N3.frac (3129592067586065357721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G014082P05AtanDown ^ 2) = (q11EdgeS004G014082P05AtanDown * q11EdgeS004G014082P05AtanDown) := pow_two q11EdgeS004G014082P05AtanDown
  have hBridge8 : (q11EdgeS004G014082P05AtanDown ^ 2) = N3.frac (3129592067586065357721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G014082P05AtanDown ^ 2)) = N3.frac (-3129592067586065357721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3129592067586065357721) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G014082P05AtanH3 = N3.frac (16044217100125145661115621517766289912801883187735) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_8aa52d8509fc341a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G014082P05AtanH4 = N3.frac (13270017687152646333548447) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_cc1e227eeffd5304
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-3129592067586065357721 : Int) * (13270017687152646333548447 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-4614415787826634160701663158974757630482112143 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G014082P05AtanDown ^ 2)) * q11EdgeS004G014082P05AtanH4) = N3.frac (-4614415787826634160701663158974757630482112143) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-4614415787826634160701663158974757630482112143 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16044217100125145661115621517766289912801883187735 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G014082P05AtanDown ^ 2)) * q11EdgeS004G014082P05AtanH4)) = N3.frac (16044217100125145661115621517766289912801883187735) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16044217100125145661115621517766289912801883187735 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16044217100125145661115621517766289912801883187735 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G014082P05AtanDown ^ 2)) * q11EdgeS004G014082P05AtanH4)) = q11EdgeS004G014082P05AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G014082P05AtanDown ^ 2) 3 2 q11EdgeS004G014082P05AtanH4 q11EdgeS004G014082P05AtanH3 q11EdgeS004G014082P05AtanH4_exact hBridge33
private theorem root158SharedFracBridge_3a65db34894bd008 : q11EdgeS004G014082P05AtanH2 = N3.frac (135796164715099691575901981816017101527536870854314572989033340656657963077) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G014082P05AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G014082P05AtanH2_exact : hsum (-q11EdgeS004G014082P05AtanDown ^ 2) 2 4 = q11EdgeS004G014082P05AtanH2 := by
  have hBridge1 : q11EdgeS004G014082P05AtanDown = N3.frac (55942757061) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (55942757061 : Int) * (55942757061 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3129592067586065357721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G014082P05AtanDown * q11EdgeS004G014082P05AtanDown) = N3.frac (3129592067586065357721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G014082P05AtanDown ^ 2) = (q11EdgeS004G014082P05AtanDown * q11EdgeS004G014082P05AtanDown) := pow_two q11EdgeS004G014082P05AtanDown
  have hBridge8 : (q11EdgeS004G014082P05AtanDown ^ 2) = N3.frac (3129592067586065357721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G014082P05AtanDown ^ 2)) = N3.frac (-3129592067586065357721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3129592067586065357721) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G014082P05AtanH2 = N3.frac (135796164715099691575901981816017101527536870854314572989033340656657963077) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_3a65db34894bd008
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G014082P05AtanH3 = N3.frac (16044217100125145661115621517766289912801883187735) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_8aa52d8509fc341a
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-3129592067586065357721 : Int) * (16044217100125145661115621517766289912801883187735 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-50211854567180360402385148237524838235877841021617357266067368574751935 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G014082P05AtanDown ^ 2)) * q11EdgeS004G014082P05AtanH3) = N3.frac (-50211854567180360402385148237524838235877841021617357266067368574751935) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-50211854567180360402385148237524838235877841021617357266067368574751935 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135796164715099691575901981816017101527536870854314572989033340656657963077 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G014082P05AtanDown ^ 2)) * q11EdgeS004G014082P05AtanH3)) = N3.frac (135796164715099691575901981816017101527536870854314572989033340656657963077) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135796164715099691575901981816017101527536870854314572989033340656657963077 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135796164715099691575901981816017101527536870854314572989033340656657963077 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G014082P05AtanDown ^ 2)) * q11EdgeS004G014082P05AtanH3)) = q11EdgeS004G014082P05AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G014082P05AtanDown ^ 2) 2 3 q11EdgeS004G014082P05AtanH3 q11EdgeS004G014082P05AtanH2 q11EdgeS004G014082P05AtanH3_exact hBridge33
private theorem root158SharedFracBridge_58fdc54cfc9c0be9 : q11EdgeS004G014082P05AtanH1 = N3.frac (821080049029847421508920403946913784703021791488641748813316352801516594862606317721850207825979209) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G014082P05AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G014082P05AtanH1_exact : hsum (-q11EdgeS004G014082P05AtanDown ^ 2) 1 5 = q11EdgeS004G014082P05AtanH1 := by
  have hBridge1 : q11EdgeS004G014082P05AtanDown = N3.frac (55942757061) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (55942757061 : Int) * (55942757061 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3129592067586065357721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G014082P05AtanDown * q11EdgeS004G014082P05AtanDown) = N3.frac (3129592067586065357721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G014082P05AtanDown ^ 2) = (q11EdgeS004G014082P05AtanDown * q11EdgeS004G014082P05AtanDown) := pow_two q11EdgeS004G014082P05AtanDown
  have hBridge8 : (q11EdgeS004G014082P05AtanDown ^ 2) = N3.frac (3129592067586065357721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G014082P05AtanDown ^ 2)) = N3.frac (-3129592067586065357721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3129592067586065357721) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G014082P05AtanH1 = N3.frac (821080049029847421508920403946913784703021791488641748813316352801516594862606317721850207825979209) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_58fdc54cfc9c0be9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G014082P05AtanH2 = N3.frac (135796164715099691575901981816017101527536870854314572989033340656657963077) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_3a65db34894bd008
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-3129592067586065357721 : Int) * (135796164715099691575901981816017101527536870854314572989033340656657963077 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-424986599900986737720984309454593139673149872889855872098222070012666520980098012330065214867517 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G014082P05AtanDown ^ 2)) * q11EdgeS004G014082P05AtanH2) = N3.frac (-424986599900986737720984309454593139673149872889855872098222070012666520980098012330065214867517) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-424986599900986737720984309454593139673149872889855872098222070012666520980098012330065214867517 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (821080049029847421508920403946913784703021791488641748813316352801516594862606317721850207825979209 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G014082P05AtanDown ^ 2)) * q11EdgeS004G014082P05AtanH2)) = N3.frac (821080049029847421508920403946913784703021791488641748813316352801516594862606317721850207825979209) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (821080049029847421508920403946913784703021791488641748813316352801516594862606317721850207825979209 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (821080049029847421508920403946913784703021791488641748813316352801516594862606317721850207825979209 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G014082P05AtanDown ^ 2)) * q11EdgeS004G014082P05AtanH2)) = q11EdgeS004G014082P05AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G014082P05AtanDown ^ 2) 1 4 q11EdgeS004G014082P05AtanH2 q11EdgeS004G014082P05AtanH1 q11EdgeS004G014082P05AtanH2_exact hBridge33
private theorem root158SharedFracBridge_64b008d91b6e5d8b : q11EdgeS004G014082P05AtanH0 = N3.frac (993309654527360810981119889149819781024979667973552084512580648727710770864349251415558175971047552911882439308894553742197) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G014082P05AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G014082P05AtanH0_exact : hsum (-q11EdgeS004G014082P05AtanDown ^ 2) 0 6 = q11EdgeS004G014082P05AtanH0 := by
  have hBridge1 : q11EdgeS004G014082P05AtanDown = N3.frac (55942757061) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (55942757061 : Int) * (55942757061 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3129592067586065357721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G014082P05AtanDown * q11EdgeS004G014082P05AtanDown) = N3.frac (3129592067586065357721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G014082P05AtanDown ^ 2) = (q11EdgeS004G014082P05AtanDown * q11EdgeS004G014082P05AtanDown) := pow_two q11EdgeS004G014082P05AtanDown
  have hBridge8 : (q11EdgeS004G014082P05AtanDown ^ 2) = N3.frac (3129592067586065357721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G014082P05AtanDown ^ 2)) = N3.frac (-3129592067586065357721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3129592067586065357721) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G014082P05AtanH0 = N3.frac (993309654527360810981119889149819781024979667973552084512580648727710770864349251415558175971047552911882439308894553742197) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_64b008d91b6e5d8b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G014082P05AtanH1 = N3.frac (821080049029847421508920403946913784703021791488641748813316352801516594862606317721850207825979209) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_58fdc54cfc9c0be9
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-3129592067586065357721 : Int) * (821080049029847421508920403946913784703021791488641748813316352801516594862606317721850207825979209 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-856548536098996036408992071339790591957062265698967927223203540438563612134608516855285041805512190940281900613231207563 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G014082P05AtanDown ^ 2)) * q11EdgeS004G014082P05AtanH1) = N3.frac (-856548536098996036408992071339790591957062265698967927223203540438563612134608516855285041805512190940281900613231207563) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-856548536098996036408992071339790591957062265698967927223203540438563612134608516855285041805512190940281900613231207563 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (993309654527360810981119889149819781024979667973552084512580648727710770864349251415558175971047552911882439308894553742197 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G014082P05AtanDown ^ 2)) * q11EdgeS004G014082P05AtanH1)) = N3.frac (993309654527360810981119889149819781024979667973552084512580648727710770864349251415558175971047552911882439308894553742197) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (993309654527360810981119889149819781024979667973552084512580648727710770864349251415558175971047552911882439308894553742197 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (993309654527360810981119889149819781024979667973552084512580648727710770864349251415558175971047552911882439308894553742197 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G014082P05AtanDown ^ 2)) * q11EdgeS004G014082P05AtanH1)) = q11EdgeS004G014082P05AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G014082P05AtanDown ^ 2) 0 5 q11EdgeS004G014082P05AtanH1 q11EdgeS004G014082P05AtanH0 q11EdgeS004G014082P05AtanH1_exact hBridge33
theorem q11EdgeS004G014082P05AtanP0_exact : (q11EdgeS004G014082P05AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G014082P05AtanP0 := by
  have hBridge1 : q11EdgeS004G014082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G014082P05AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_9e05e72cad74eb8e : q11EdgeS004G014082P05AtanP1 = N3.frac (3129592067586065357721) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G014082P05AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G014082P05AtanP1_exact : (q11EdgeS004G014082P05AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G014082P05AtanP1 := by
  have hBridge1 : q11EdgeS004G014082P05AtanP1 = N3.frac (3129592067586065357721) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_9e05e72cad74eb8e
  have hBridge2 : q11EdgeS004G014082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G014082P05AtanDown = N3.frac (55942757061) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (55942757061 : Int) * (55942757061 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3129592067586065357721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G014082P05AtanDown * q11EdgeS004G014082P05AtanDown) = N3.frac (3129592067586065357721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G014082P05AtanDown ^ 2) = (q11EdgeS004G014082P05AtanDown * q11EdgeS004G014082P05AtanDown) := pow_two q11EdgeS004G014082P05AtanDown
  have hBridge10 : (q11EdgeS004G014082P05AtanDown ^ 2) = N3.frac (3129592067586065357721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (3129592067586065357721 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3129592067586065357721 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G014082P05AtanP0 * (q11EdgeS004G014082P05AtanDown ^ 2)) = N3.frac (3129592067586065357721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3129592067586065357721 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (3129592067586065357721 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G014082P05AtanP0 * (q11EdgeS004G014082P05AtanDown ^ 2)) = q11EdgeS004G014082P05AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G014082P05AtanDown ^ 2) 0 q11EdgeS004G014082P05AtanP0 q11EdgeS004G014082P05AtanP1 q11EdgeS004G014082P05AtanP0_exact hBridge19
private theorem root158SharedFracBridge_2f7120bbf9fc4a4d : q11EdgeS004G014082P05AtanP2 = N3.frac (9794346509497623477877790202134643694313841) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G014082P05AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G014082P05AtanP2_exact : (q11EdgeS004G014082P05AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G014082P05AtanP2 := by
  have hBridge1 : q11EdgeS004G014082P05AtanP2 = N3.frac (9794346509497623477877790202134643694313841) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_2f7120bbf9fc4a4d
  have hBridge2 : q11EdgeS004G014082P05AtanP1 = N3.frac (3129592067586065357721) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_9e05e72cad74eb8e
  have hBridge3 : q11EdgeS004G014082P05AtanDown = N3.frac (55942757061) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (55942757061 : Int) * (55942757061 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3129592067586065357721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G014082P05AtanDown * q11EdgeS004G014082P05AtanDown) = N3.frac (3129592067586065357721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G014082P05AtanDown ^ 2) = (q11EdgeS004G014082P05AtanDown * q11EdgeS004G014082P05AtanDown) := pow_two q11EdgeS004G014082P05AtanDown
  have hBridge10 : (q11EdgeS004G014082P05AtanDown ^ 2) = N3.frac (3129592067586065357721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3129592067586065357721 : Int) * (3129592067586065357721 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (9794346509497623477877790202134643694313841 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G014082P05AtanP1 * (q11EdgeS004G014082P05AtanDown ^ 2)) = N3.frac (9794346509497623477877790202134643694313841) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9794346509497623477877790202134643694313841 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (9794346509497623477877790202134643694313841 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G014082P05AtanP1 * (q11EdgeS004G014082P05AtanDown ^ 2)) = q11EdgeS004G014082P05AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G014082P05AtanDown ^ 2) 1 q11EdgeS004G014082P05AtanP1 q11EdgeS004G014082P05AtanP2 q11EdgeS004G014082P05AtanP1_exact hBridge19
private theorem root158SharedFracBridge_8a6853c64799b769 : q11EdgeS004G014082P05AtanP3 = N3.frac (30652309143313029782451434639652722616331198656414265199306516361) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G014082P05AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G014082P05AtanP3_exact : (q11EdgeS004G014082P05AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G014082P05AtanP3 := by
  have hBridge1 : q11EdgeS004G014082P05AtanP3 = N3.frac (30652309143313029782451434639652722616331198656414265199306516361) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_8a6853c64799b769
  have hBridge2 : q11EdgeS004G014082P05AtanP2 = N3.frac (9794346509497623477877790202134643694313841) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_2f7120bbf9fc4a4d
  have hBridge3 : q11EdgeS004G014082P05AtanDown = N3.frac (55942757061) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (55942757061 : Int) * (55942757061 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3129592067586065357721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G014082P05AtanDown * q11EdgeS004G014082P05AtanDown) = N3.frac (3129592067586065357721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G014082P05AtanDown ^ 2) = (q11EdgeS004G014082P05AtanDown * q11EdgeS004G014082P05AtanDown) := pow_two q11EdgeS004G014082P05AtanDown
  have hBridge10 : (q11EdgeS004G014082P05AtanDown ^ 2) = N3.frac (3129592067586065357721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (9794346509497623477877790202134643694313841 : Int) * (3129592067586065357721 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (30652309143313029782451434639652722616331198656414265199306516361 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G014082P05AtanP2 * (q11EdgeS004G014082P05AtanDown ^ 2)) = N3.frac (30652309143313029782451434639652722616331198656414265199306516361) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (30652309143313029782451434639652722616331198656414265199306516361 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (30652309143313029782451434639652722616331198656414265199306516361 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G014082P05AtanP2 * (q11EdgeS004G014082P05AtanDown ^ 2)) = q11EdgeS004G014082P05AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G014082P05AtanDown ^ 2) 2 q11EdgeS004G014082P05AtanP2 q11EdgeS004G014082P05AtanP3 q11EdgeS004G014082P05AtanP2_exact hBridge19
private theorem root158SharedFracBridge_006f5988fd8f56da : q11EdgeS004G014082P05AtanP4 = N3.frac (95929223548108280627945175515558891185419327571066874010567988409990243059235804173281) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G014082P05AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G014082P05AtanP4_exact : (q11EdgeS004G014082P05AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G014082P05AtanP4 := by
  have hBridge1 : q11EdgeS004G014082P05AtanP4 = N3.frac (95929223548108280627945175515558891185419327571066874010567988409990243059235804173281) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_006f5988fd8f56da
  have hBridge2 : q11EdgeS004G014082P05AtanP3 = N3.frac (30652309143313029782451434639652722616331198656414265199306516361) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_8a6853c64799b769
  have hBridge3 : q11EdgeS004G014082P05AtanDown = N3.frac (55942757061) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (55942757061 : Int) * (55942757061 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3129592067586065357721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G014082P05AtanDown * q11EdgeS004G014082P05AtanDown) = N3.frac (3129592067586065357721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G014082P05AtanDown ^ 2) = (q11EdgeS004G014082P05AtanDown * q11EdgeS004G014082P05AtanDown) := pow_two q11EdgeS004G014082P05AtanDown
  have hBridge10 : (q11EdgeS004G014082P05AtanDown ^ 2) = N3.frac (3129592067586065357721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (30652309143313029782451434639652722616331198656414265199306516361 : Int) * (3129592067586065357721 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (95929223548108280627945175515558891185419327571066874010567988409990243059235804173281 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G014082P05AtanP3 * (q11EdgeS004G014082P05AtanDown ^ 2)) = N3.frac (95929223548108280627945175515558891185419327571066874010567988409990243059235804173281) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (95929223548108280627945175515558891185419327571066874010567988409990243059235804173281 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (95929223548108280627945175515558891185419327571066874010567988409990243059235804173281 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G014082P05AtanP3 * (q11EdgeS004G014082P05AtanDown ^ 2)) = q11EdgeS004G014082P05AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G014082P05AtanDown ^ 2) 3 q11EdgeS004G014082P05AtanP3 q11EdgeS004G014082P05AtanP4 q11EdgeS004G014082P05AtanP3_exact hBridge19
private theorem root158SharedFracBridge_3d959b726eba79f8 : q11EdgeS004G014082P05AtanP5 = N3.frac (300219337065850062624846856143474684722906705798710159582286636258670174287478497631696479927532033935252601) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G014082P05AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G014082P05AtanP5_exact : (q11EdgeS004G014082P05AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G014082P05AtanP5 := by
  have hBridge1 : q11EdgeS004G014082P05AtanP5 = N3.frac (300219337065850062624846856143474684722906705798710159582286636258670174287478497631696479927532033935252601) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_3d959b726eba79f8
  have hBridge2 : q11EdgeS004G014082P05AtanP4 = N3.frac (95929223548108280627945175515558891185419327571066874010567988409990243059235804173281) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_006f5988fd8f56da
  have hBridge3 : q11EdgeS004G014082P05AtanDown = N3.frac (55942757061) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (55942757061 : Int) * (55942757061 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3129592067586065357721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G014082P05AtanDown * q11EdgeS004G014082P05AtanDown) = N3.frac (3129592067586065357721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G014082P05AtanDown ^ 2) = (q11EdgeS004G014082P05AtanDown * q11EdgeS004G014082P05AtanDown) := pow_two q11EdgeS004G014082P05AtanDown
  have hBridge10 : (q11EdgeS004G014082P05AtanDown ^ 2) = N3.frac (3129592067586065357721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (95929223548108280627945175515558891185419327571066874010567988409990243059235804173281 : Int) * (3129592067586065357721 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (300219337065850062624846856143474684722906705798710159582286636258670174287478497631696479927532033935252601 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G014082P05AtanP4 * (q11EdgeS004G014082P05AtanDown ^ 2)) = N3.frac (300219337065850062624846856143474684722906705798710159582286636258670174287478497631696479927532033935252601) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (300219337065850062624846856143474684722906705798710159582286636258670174287478497631696479927532033935252601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (300219337065850062624846856143474684722906705798710159582286636258670174287478497631696479927532033935252601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G014082P05AtanP4 * (q11EdgeS004G014082P05AtanDown ^ 2)) = q11EdgeS004G014082P05AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G014082P05AtanDown ^ 2) 4 q11EdgeS004G014082P05AtanP4 q11EdgeS004G014082P05AtanP5 q11EdgeS004G014082P05AtanP4_exact hBridge19
private theorem root158SharedFracBridge_5233fca71ae8c91f : q11EdgeS004G014082P05AtanP6 = N3.frac (939564055817231565774432809561689712092702637250784226557859065251238550833695428402780093338644837108966889355666793957560682321) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G014082P05AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G014082P05AtanP6_exact : (q11EdgeS004G014082P05AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G014082P05AtanP6 := by
  have hBridge1 : q11EdgeS004G014082P05AtanP6 = N3.frac (939564055817231565774432809561689712092702637250784226557859065251238550833695428402780093338644837108966889355666793957560682321) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_5233fca71ae8c91f
  have hBridge2 : q11EdgeS004G014082P05AtanP5 = N3.frac (300219337065850062624846856143474684722906705798710159582286636258670174287478497631696479927532033935252601) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_3d959b726eba79f8
  have hBridge3 : q11EdgeS004G014082P05AtanDown = N3.frac (55942757061) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (55942757061 : Int) * (55942757061 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3129592067586065357721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G014082P05AtanDown * q11EdgeS004G014082P05AtanDown) = N3.frac (3129592067586065357721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G014082P05AtanDown ^ 2) = (q11EdgeS004G014082P05AtanDown * q11EdgeS004G014082P05AtanDown) := pow_two q11EdgeS004G014082P05AtanDown
  have hBridge10 : (q11EdgeS004G014082P05AtanDown ^ 2) = N3.frac (3129592067586065357721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (300219337065850062624846856143474684722906705798710159582286636258670174287478497631696479927532033935252601 : Int) * (3129592067586065357721 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (939564055817231565774432809561689712092702637250784226557859065251238550833695428402780093338644837108966889355666793957560682321 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G014082P05AtanP5 * (q11EdgeS004G014082P05AtanDown ^ 2)) = N3.frac (939564055817231565774432809561689712092702637250784226557859065251238550833695428402780093338644837108966889355666793957560682321) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (939564055817231565774432809561689712092702637250784226557859065251238550833695428402780093338644837108966889355666793957560682321 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (939564055817231565774432809561689712092702637250784226557859065251238550833695428402780093338644837108966889355666793957560682321 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G014082P05AtanP5 * (q11EdgeS004G014082P05AtanDown ^ 2)) = q11EdgeS004G014082P05AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G014082P05AtanDown ^ 2) 5 q11EdgeS004G014082P05AtanP5 q11EdgeS004G014082P05AtanP6 q11EdgeS004G014082P05AtanP5_exact hBridge19
def q11EdgeS004G014082P05AtanSeries : QI := ⟨((873316223810915121787228163062407718575166825479804760662892803700912934210007232964424159072262770945644437463482996637850143115665656371709416220265687975211 : Rat) / (5005 * 2 ^ 520)), ((873316223826539513754148566910519175019079105430586295691056095219628821696894558189687673559249123273822649140186574946729035719296767575055450430031146613461 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS004G014082P05AtanShifted : QI := ⟨((842894639477645297318659969609454037701383460406013279608907770104260791759042611901682229116727044464225381122690888721363983381603828203473203404457512596769813547095650107 : Rat) / (477313995361328125 * 2 ^ 520)), ((168578927895827071090625982721798268845049154672383127753186813217273295384773171009179282895783438880153862944384118683846267299773682588070585428525145660898132450206607809 : Rat) / (95462799072265625 * 2 ^ 520))⟩
def q11EdgeS004G014082P05AtanPositive : QI := ⟨((346118249403295082908773320119655030197827130081659684644319460708784863597109087937678627053102946708438955411123727858603270821553697309865053948777408653401532432729970239 : Rat) / (95462799072265625 * 2 ^ 520)), ((1730591247017965472686528204594072552542705970580511849257045746246252772786050619481267895453207581552334094060893919144153801152062290363905559666561337170844465507879653573 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS004G014082P05AtanValue : QI := ⟨((580714165349 : Rat) / 549755813888), ((290357082675 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_5253c1ac3b48bee8 : q11EdgeS004G014082P05AtanSeries.lo = N3.frac (873316223810915121787228163062407718575166825479804760662892803700912934210007232964424159072262770945644437463482996637850143115665656371709416220265687975211) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G014082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2b15af22ca3f12eb : q11EdgeS004G014082P05AtanSeries.hi = N3.frac (873316223826539513754148566910519175019079105430586295691056095219628821696894558189687673559249123273822649140186574946729035719296767575055450430031146613461) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G014082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G014082P05AtanSeries_exact : atser q11EdgeS004G014082P05AtanRatio = q11EdgeS004G014082P05AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G014082P05AtanRatio q11EdgeS004G014082P05AtanDown q11EdgeS004G014082P05AtanUp q11EdgeS004G014082P05AtanH0 q11EdgeS004G014082P05AtanP6 q11EdgeS004G014082P05AtanSeries
    q11EdgeS004G014082P05AtanDown_exact q11EdgeS004G014082P05AtanUp_exact q11EdgeS004G014082P05AtanH0_exact q11EdgeS004G014082P05AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G014082P05AtanDown = N3.frac (55942757061) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G014082P05AtanUp = N3.frac (27971378531) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G014082P05AtanH0 = N3.frac (993309654527360810981119889149819781024979667973552084512580648727710770864349251415558175971047552911882439308894553742197) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_64b008d91b6e5d8b
  have hBridge7 : q11EdgeS004G014082P05AtanP6 = N3.frac (939564055817231565774432809561689712092702637250784226557859065251238550833695428402780093338644837108966889355666793957560682321) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_5233fca71ae8c91f
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (55942757061 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 55942757061 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G014082P05AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (55942757061 : Int) * (993309654527360810981119889149819781024979667973552084512580648727710770864349251415558175971047552911882439308894553742197 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (55568480689569984626208731016423617841812655137908866437117439829944102393137327157797781394060601022227982442449564756465735195403017 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G014082P05AtanDown * q11EdgeS004G014082P05AtanH0) = N3.frac (55568480689569984626208731016423617841812655137908866437117439829944102393137327157797781394060601022227982442449564756465735195403017) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (55942757061 : Int) * (939564055817231565774432809561689712092702637250784226557859065251238550833695428402780093338644837108966889355666793957560682321 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (52561803717831229301699736990377285456265097546634630918057093947626585178647122364003046018650712525348852275916934278032559995249100618581 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G014082P05AtanDown * q11EdgeS004G014082P05AtanP6) = N3.frac (52561803717831229301699736990377285456265097546634630918057093947626585178647122364003046018650712525348852275916934278032559995249100618581) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (52561803717831229301699736990377285456265097546634630918057093947626585178647122364003046018650712525348852275916934278032559995249100618581 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (52561803717831229301699736990377285456265097546634630918057093947626585178647122364003046018650712525348852275916934278032559995249100618581 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G014082P05AtanDown * q11EdgeS004G014082P05AtanP6) / (13 : Rat)) = N3.frac (52561803717831229301699736990377285456265097546634630918057093947626585178647122364003046018650712525348852275916934278032559995249100618581) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((55568480689569984626208731016423617841812655137908866437117439829944102393137327157797781394060601022227982442449564756465735195403017 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (52561803717831229301699736990377285456265097546634630918057093947626585178647122364003046018650712525348852275916934278032559995249100618581 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (873316223810915121787228163062407718575166825479804760662892803700912934210007232964424159072262770945644437463482996637850143115665656371709416220265687975211 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G014082P05AtanDown * q11EdgeS004G014082P05AtanH0) - ((q11EdgeS004G014082P05AtanDown * q11EdgeS004G014082P05AtanP6) / (13 : Rat))) = N3.frac (873316223810915121787228163062407718575166825479804760662892803700912934210007232964424159072262770945644437463482996637850143115665656371709416220265687975211) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((55568480689569984626208731016423617841812655137908866437117439829944102393137327157797781394060601022227982442449564756465735195403017 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (52561803717831229301699736990377285456265097546634630918057093947626585178647122364003046018650712525348852275916934278032559995249100618581 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (873316223810915162259817025792454280883964308070314561987017914609578741113969572636894746630546991227989871824531641156466395571705050456780612562073164282581 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G014082P05AtanDown * q11EdgeS004G014082P05AtanH0) + ((q11EdgeS004G014082P05AtanDown * q11EdgeS004G014082P05AtanP6) / (13 : Rat))) = N3.frac (873316223810915162259817025792454280883964308070314561987017914609578741113969572636894746630546991227989871824531641156466395571705050456780612562073164282581) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((27971378531 : Int) * 1099511627776 - (55942757061 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS004G014082P05AtanUp - q11EdgeS004G014082P05AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((873316223810915162259817025792454280883964308070314561987017914609578741113969572636894746630546991227989871824531641156466395571705050456780612562073164282581 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (873316223826539513754148566910519175019079105430586295691056095219628821696894558189687673559249123273822649140186574946729035719296767575055450430031146613461 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G014082P05AtanDown * q11EdgeS004G014082P05AtanH0) + ((q11EdgeS004G014082P05AtanDown * q11EdgeS004G014082P05AtanP6) / (13 : Rat))) + (q11EdgeS004G014082P05AtanUp - q11EdgeS004G014082P05AtanDown)) = N3.frac (873316223826539513754148566910519175019079105430586295691056095219628821696894558189687673559249123273822649140186574946729035719296767575055450430031146613461) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G014082P05AtanSeries.lo = N3.frac (873316223810915121787228163062407718575166825479804760662892803700912934210007232964424159072262770945644437463482996637850143115665656371709416220265687975211) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5253c1ac3b48bee8
  have hBridge52 : q11EdgeS004G014082P05AtanSeries.hi = N3.frac (873316223826539513754148566910519175019079105430586295691056095219628821696894558189687673559249123273822649140186574946729035719296767575055450430031146613461) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2b15af22ca3f12eb
  have hInt53 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (873316223810915121787228163062407718575166825479804760662892803700912934210007232964424159072262770945644437463482996637850143115665656371709416220265687975211 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (873316223810915121787228163062407718575166825479804760662892803700912934210007232964424159072262770945644437463482996637850143115665656371709416220265687975211 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G014082P05AtanDown * q11EdgeS004G014082P05AtanH0) - ((q11EdgeS004G014082P05AtanDown * q11EdgeS004G014082P05AtanP6) / (13 : Rat))) = q11EdgeS004G014082P05AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (873316223826539513754148566910519175019079105430586295691056095219628821696894558189687673559249123273822649140186574946729035719296767575055450430031146613461 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (873316223826539513754148566910519175019079105430586295691056095219628821696894558189687673559249123273822649140186574946729035719296767575055450430031146613461 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G014082P05AtanDown * q11EdgeS004G014082P05AtanH0) + ((q11EdgeS004G014082P05AtanDown * q11EdgeS004G014082P05AtanP6) / (13 : Rat))) + (q11EdgeS004G014082P05AtanUp - q11EdgeS004G014082P05AtanDown)) = q11EdgeS004G014082P05AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_e7ce29855d5ae28e : q11EdgeS004G014082P05AtanShifted.lo = N3.frac (842894639477645297318659969609454037701383460406013279608907770104260791759042611901682229116727044464225381122690888721363983381603828203473203404457512596769813547095650107) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G014082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4abf5169e27ca1e2 : q11EdgeS004G014082P05AtanShifted.hi = N3.frac (168578927895827071090625982721798268845049154672383127753186813217273295384773171009179282895783438880153862944384118683846267299773682588070585428525145660898132450206607809) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G014082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G014082P05AtanShifted_exact : atanS q11EdgeS004G014082P05AtanReduced = q11EdgeS004G014082P05AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G014082P05AtanReduced q11EdgeS004G014082P05AtanRatio q11EdgeS004G014082P05AtanIndex q11EdgeS004G014082P05AtanSeries q11EdgeS004G014082P05AtanShifted
    q11EdgeS004G014082P05AtanIndex_exact q11EdgeS004G014082P05AtanRatio_exact q11EdgeS004G014082P05AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G014082P05AtanSeries.lo = N3.frac (873316223810915121787228163062407718575166825479804760662892803700912934210007232964424159072262770945644437463482996637850143115665656371709416220265687975211) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5253c1ac3b48bee8
  have hBridge9 : q11EdgeS004G014082P05AtanSeries.hi = N3.frac (873316223826539513754148566910519175019079105430586295691056095219628821696894558189687673559249123273822649140186574946729035719296767575055450430031146613461) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2b15af22ca3f12eb
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((463647609000806116214 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (873316223810915121787228163062407718575166825479804760662892803700912934210007232964424159072262770945644437463482996637850143115665656371709416220265687975211 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (842894639477645297318659969609454037701383460406013279608907770104260791759042611901682229116727044464225381122690888721363983381603828203473203404457512596769813547095650107 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS004G014082P05AtanSeries.lo) = N3.frac (842894639477645297318659969609454037701383460406013279608907770104260791759042611901682229116727044464225381122690888721363983381603828203473203404457512596769813547095650107) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt17 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt18 : ((463647609000806116215 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (873316223826539513754148566910519175019079105430586295691056095219628821696894558189687673559249123273822649140186574946729035719296767575055450430031146613461 : Int) * 1000000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (168578927895827071090625982721798268845049154672383127753186813217273295384773171009179282895783438880153862944384118683846267299773682588070585428525145660898132450206607809 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS004G014082P05AtanSeries.hi) = N3.frac (168578927895827071090625982721798268845049154672383127753186813217273295384773171009179282895783438880153862944384118683846267299773682588070585428525145660898132450206607809) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G014082P05AtanShifted.lo = N3.frac (842894639477645297318659969609454037701383460406013279608907770104260791759042611901682229116727044464225381122690888721363983381603828203473203404457512596769813547095650107) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e7ce29855d5ae28e
  have hBridge21 : q11EdgeS004G014082P05AtanShifted.hi = N3.frac (168578927895827071090625982721798268845049154672383127753186813217273295384773171009179282895783438880153862944384118683846267299773682588070585428525145660898132450206607809) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4abf5169e27ca1e2
  have hInt22 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (842894639477645297318659969609454037701383460406013279608907770104260791759042611901682229116727044464225381122690888721363983381603828203473203404457512596769813547095650107 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (842894639477645297318659969609454037701383460406013279608907770104260791759042611901682229116727044464225381122690888721363983381603828203473203404457512596769813547095650107 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS004G014082P05AtanSeries.lo) = q11EdgeS004G014082P05AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt27 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt28 : (168578927895827071090625982721798268845049154672383127753186813217273295384773171009179282895783438880153862944384118683846267299773682588070585428525145660898132450206607809 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (168578927895827071090625982721798268845049154672383127753186813217273295384773171009179282895783438880153862944384118683846267299773682588070585428525145660898132450206607809 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS004G014082P05AtanSeries.hi) = q11EdgeS004G014082P05AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G014082P05AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_10d9d0d73d6726d5 : q11EdgeS004G014082P05AtanPositive.lo = N3.frac (346118249403295082908773320119655030197827130081659684644319460708784863597109087937678627053102946708438955411123727858603270821553697309865053948777408653401532432729970239) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G014082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_762139fd0467289a : q11EdgeS004G014082P05AtanPositive.hi = N3.frac (1730591247017965472686528204594072552542705970580511849257045746246252772786050619481267895453207581552334094060893919144153801152062290363905559666561337170844465507879653573) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G014082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G014082P05AtanPositive_exact : atanP q11EdgeS004G014082P05AtanMagnitude = q11EdgeS004G014082P05AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G014082P05AtanMagnitude q11EdgeS004G014082P05AtanReduced q11EdgeS004G014082P05AtanShifted q11EdgeS004G014082P05AtanPositive
    q11EdgeS004G014082P05AtanReduced_exact q11EdgeS004G014082P05AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G014082P05AtanMagnitude = N3.frac (3519077792789606066333) (1989193025325000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1989193025325000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1989193025324999999999 rfl
  have hInt7 : (1 : Int) * 1989193025325000000000 < (3519077792789606066333 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1529884767464606066332 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G014082P05AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G014082P05AtanShifted.lo = N3.frac (842894639477645297318659969609454037701383460406013279608907770104260791759042611901682229116727044464225381122690888721363983381603828203473203404457512596769813547095650107) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e7ce29855d5ae28e
  have hBridge24 : q11EdgeS004G014082P05AtanShifted.hi = N3.frac (168578927895827071090625982721798268845049154672383127753186813217273295384773171009179282895783438880153862944384118683846267299773682588070585428525145660898132450206607809) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4abf5169e27ca1e2
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt32 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) - (168578927895827071090625982721798268845049154672383127753186813217273295384773171009179282895783438880153862944384118683846267299773682588070585428525145660898132450206607809 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (346118249403295082908773320119655030197827130081659684644319460708784863597109087937678627053102946708438955411123727858603270821553697309865053948777408653401532432729970239 : Int) * 100000000000000000000 * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G014082P05AtanShifted.hi) = N3.frac (346118249403295082908773320119655030197827130081659684644319460708784863597109087937678627053102946708438955411123727858603270821553697309865053948777408653401532432729970239) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) - (842894639477645297318659969609454037701383460406013279608907770104260791759042611901682229116727044464225381122690888721363983381603828203473203404457512596769813547095650107 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (1730591247017965472686528204594072552542705970580511849257045746246252772786050619481267895453207581552334094060893919144153801152062290363905559666561337170844465507879653573 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G014082P05AtanShifted.lo) = N3.frac (1730591247017965472686528204594072552542705970580511849257045746246252772786050619481267895453207581552334094060893919144153801152062290363905559666561337170844465507879653573) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G014082P05AtanPositive.lo = N3.frac (346118249403295082908773320119655030197827130081659684644319460708784863597109087937678627053102946708438955411123727858603270821553697309865053948777408653401532432729970239) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_10d9d0d73d6726d5
  have hBridge46 : q11EdgeS004G014082P05AtanPositive.hi = N3.frac (1730591247017965472686528204594072552542705970580511849257045746246252772786050619481267895453207581552334094060893919144153801152062290363905559666561337170844465507879653573) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_762139fd0467289a
  have hInt47 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (346118249403295082908773320119655030197827130081659684644319460708784863597109087937678627053102946708438955411123727858603270821553697309865053948777408653401532432729970239 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (346118249403295082908773320119655030197827130081659684644319460708784863597109087937678627053102946708438955411123727858603270821553697309865053948777408653401532432729970239 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G014082P05AtanShifted.hi) = q11EdgeS004G014082P05AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (1730591247017965472686528204594072552542705970580511849257045746246252772786050619481267895453207581552334094060893919144153801152062290363905559666561337170844465507879653573 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (1730591247017965472686528204594072552542705970580511849257045746246252772786050619481267895453207581552334094060893919144153801152062290363905559666561337170844465507879653573 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G014082P05AtanShifted.lo) = q11EdgeS004G014082P05AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G014082P05AtanValue_exact : atanI q11EdgeS004G014082P05AtanArgument = q11EdgeS004G014082P05AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G014082P05AtanArgument q11EdgeS004G014082P05AtanMagnitude q11EdgeS004G014082P05AtanPositive q11EdgeS004G014082P05AtanValue
    q11EdgeS004G014082P05AtanMagnitude_exact q11EdgeS004G014082P05AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G014082P05AtanArgument = N3.frac (3519077792789606066333) (1989193025325000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1989193025325000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1989193025324999999999 rfl
  have hInt7 : (0 : Int) * 1989193025325000000000 ≤ (3519077792789606066333 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3519077792789606066333 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G014082P05AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G014082P05AtanPositive.lo = N3.frac (346118249403295082908773320119655030197827130081659684644319460708784863597109087937678627053102946708438955411123727858603270821553697309865053948777408653401532432729970239) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_10d9d0d73d6726d5
  have hBridge10 : q11EdgeS004G014082P05AtanPositive.hi = N3.frac (1730591247017965472686528204594072552542705970580511849257045746246252772786050619481267895453207581552334094060893919144153801152062290363905559666561337170844465507879653573) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_762139fd0467289a
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1161428330698 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) ≤ (346118249403295082908773320119655030197827130081659684644319460708784863597109087937678627053102946708438955411123727858603270821553697309865053948777408653401532432729970239 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 318633571697528531989825260028479837461456600539589886644922589098689433760294059409976064226269716205199887777971468389811716576587125338113425082275879643786796942925758464 rfl
  have hInt13 : (346118249403295082908773320119655030197827130081659684644319460708784863597109087937678627053102946708438955411123727858603270821553697309865053948777408653401532432729970239 : Int) * 1099511627776 < ((1161428330698 : Int)+1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 9032828152875269198495028623962837675429268269320898782354876847733559259813863533839272015553289925603869303197294718210930803656002506524760529420657956213203057074241535 rfl
  have hBridge14 : (rdn q11EdgeS004G014082P05AtanPositive.lo) = N3.frac (1161428330698) 1099511627776 := root129_rdn_cert (1161428330698 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((1161428330700 : Int)-1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) < (1730591247017965472686528204594072552542705970580511849257045746246252772786050619481267895453207581552334094060893919144153801152062290363905559666561337170844465507879653573 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1593172113154367092561831702157399808654726363771091019849653178867623784884200782806606237463876543379081181582082891189425550541692642592998258631933967089444454360204443647 rfl
  have hInt17 : (1730591247017965472686528204594072552542705970580511849257045746246252772786050619481267895453207581552334094060893919144153801152062290363905559666561337170844465507879653573 : Int) * 1099511627776 ≤ (1161428330700 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 45159886097651913379769741104813567029702980273462907286734150864491180216338831912470443745238487274937603823760924350687686359522996630192669426548720910555545639795556352 rfl
  have hBridge18 : (rup q11EdgeS004G014082P05AtanPositive.hi) = N3.frac (1161428330700) 1099511627776 := root129_rup_cert (1161428330700 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G014082P05AtanValue.lo = N3.frac (580714165349) (549755813888) := rfl
  have hBridge20 : q11EdgeS004G014082P05AtanValue.hi = N3.frac (290357082675) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1161428330698 : Int) * 549755813888 = (580714165349 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G014082P05AtanPositive.lo) = q11EdgeS004G014082P05AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1161428330700 : Int) * 274877906944 = (290357082675 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G014082P05AtanPositive.hi) = q11EdgeS004G014082P05AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G014082P05 : EV := ⟨⟨((-12547740943 : Rat) / 274877906944), ((-50190963769 : Rat) / 1099511627776)⟩, ⟨((806083885499 : Rat) / 2199023255552), ((806083885501 : Rat) / 2199023255552)⟩, ⟨((580714165349 : Rat) / 549755813888), ((290357082675 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS004G014082P05AtU_exact : edge q11EdgeS004G014082P05U q11EdgeS004G014082Y = q11EdgeS004G014082P05 := by
  refine q11Edge082_exact q11EdgeS004G014082P05U q11EdgeS004G014082Y q11EdgeS004G014082P05LogArgument q11EdgeS004G014082P05AtanArgument q11EdgeS004G014082P05LogValue q11EdgeS004G014082P05AtanValue q11EdgeS004G014082P05
    q11EdgeS004G014082P05LogArgument_exact q11EdgeS004G014082P05AtanArgument_exact q11EdgeS004G014082P05LogValue_exact q11EdgeS004G014082P05AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G014082P05U = N3.frac (3519077792789606066333) (2801816433096365522500) := rfl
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
  have hInt17 : 0 < (2801816433096365522500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2801816433096365522499 rfl
  have hInt18 : (0 : Int) * 2801816433096365522500 ≤ (3519077792789606066333 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3519077792789606066333 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G014082P05U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1120726573238546209 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1120726573238546208 rfl
  have hInt22 : (0 : Int) * 1120726573238546209 ≤ (795677210130000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 795677210130000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G014082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G014082P05LogValue.lo = N3.frac (806083885499) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G014082P05LogValue.hi = N3.frac (806083885501) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (806083885499 : Int) * (2199023255552 : Int) = (806083885499 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G014082P05LogValue.lo) = N3.frac (806083885499) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (806083885501 : Int) * (2199023255552 : Int) = (806083885501 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G014082P05LogValue.hi) = N3.frac (806083885501) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G014082P05AtanValue.lo = N3.frac (580714165349) (549755813888) := rfl
  have hBridge37 : q11EdgeS004G014082P05AtanValue.hi = N3.frac (290357082675) (274877906944) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((806083885499 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1392939370053 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G014082P05LogValue.lo) - (1 : Rat)) = N3.frac (-1392939370053) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (2801816433096365522500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (6161259494166662111026919505920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3519077792789606066333 : Int) * (-1392939370053 : Int) * (6161259494166662111026919505920000 : Int) = (-4901862003855855539603916351725649 : Int) * 2801816433096365522500 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G014082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G014082P05LogValue.lo) - (1 : Rat))) = N3.frac (-4901862003855855539603916351725649) (6161259494166662111026919505920000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1120726573238546209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4813483979817704774239780864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (795677210130000000 : Int) * (580714165349 : Int) * (4813483979817704774239780864 : Int) = (3609851773186436232698203125 : Int) * 1120726573238546209 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS004G014082Y * q11EdgeS004G014082P05AtanValue.lo) = N3.frac (3609851773186436232698203125) (4813483979817704774239780864) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (6161259494166662111026919505920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4813483979817704774239780864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (6161259494166662111026919505920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-4901862003855855539603916351725649 : Int) * 4813483979817704774239780864 + (3609851773186436232698203125 : Int) * 6161259494166662111026919505920000) * (6161259494166662111026919505920000 : Int) = (-281251734177217161750216351725649 : Int) * 6161259494166662111026919505920000 * 4813483979817704774239780864 := rfl
  have hBridge57 : ((q11EdgeS004G014082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G014082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS004G014082Y * q11EdgeS004G014082P05AtanValue.lo)) = N3.frac (-281251734177217161750216351725649) (6161259494166662111026919505920000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((806083885501 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1392939370051 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G014082P05LogValue.hi) - (1 : Rat)) = N3.frac (-1392939370051) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (2801816433096365522500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (6161259494166662111026919505920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (3519077792789606066333 : Int) * (-1392939370051 : Int) * (6161259494166662111026919505920000 : Int) = (-4901862003848817384018337139592983 : Int) * 2801816433096365522500 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS004G014082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G014082P05LogValue.hi) - (1 : Rat))) = N3.frac (-4901862003848817384018337139592983) (6161259494166662111026919505920000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1120726573238546209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2406741989908852387119890432 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (795677210130000000 : Int) * (290357082675 : Int) * (2406741989908852387119890432 : Int) = (1804925886596326230451171875 : Int) * 1120726573238546209 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS004G014082Y * q11EdgeS004G014082P05AtanValue.hi) = N3.frac (1804925886596326230451171875) (2406741989908852387119890432) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (6161259494166662111026919505920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2406741989908852387119890432 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (6161259494166662111026919505920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-4901862003848817384018337139592983 : Int) * 2406741989908852387119890432 + (1804925886596326230451171875 : Int) * 6161259494166662111026919505920000) * (6161259494166662111026919505920000 : Int) = (-281251734162222234063337139592983 : Int) * 6161259494166662111026919505920000 * 2406741989908852387119890432 := rfl
  have hBridge77 : ((q11EdgeS004G014082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G014082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS004G014082Y * q11EdgeS004G014082P05AtanValue.hi)) = N3.frac (-281251734162222234063337139592983) (6161259494166662111026919505920000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (6161259494166662111026919505920000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-50190963772 : Int) * 6161259494166662111026919505920000 ≤ (-281251734177217161750216351725649 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1595089774894092632350380970213376 rfl
  have hInt80 : (-281251734177217161750216351725649 : Int) * 1099511627776 < ((-50190963772 : Int)+1) * 6161259494166662111026919505920000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4566169719272569478676538535706623 rfl
  have hBridge81 : (rdn ((q11EdgeS004G014082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G014082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS004G014082Y * q11EdgeS004G014082P05AtanValue.lo))) = N3.frac (-50190963772) 1099511627776 := root129_rdn_cert (-50190963772 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (6161259494166662111026919505920000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-50190963769 : Int)-1) * 6161259494166662111026919505920000 < (-281251734162222234063337139592983 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5759668135944741379780544080904191 rfl
  have hInt84 : (-281251734162222234063337139592983 : Int) * 1099511627776 ≤ (-50190963769 : Int) * 6161259494166662111026919505920000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 401591358221920731246375425015808 rfl
  have hBridge85 : (rup ((q11EdgeS004G014082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G014082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS004G014082Y * q11EdgeS004G014082P05AtanValue.hi))) = N3.frac (-50190963769) 1099511627776 := root129_rup_cert (-50190963769 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G014082P05.g.lo = N3.frac (-12547740943) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-50190963772 : Int) * 274877906944 = (-12547740943 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G014082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G014082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS004G014082Y * q11EdgeS004G014082P05AtanValue.lo))) = q11EdgeS004G014082P05.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G014082P05.g.hi = N3.frac (-50190963769) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-50190963769 : Int) * 1099511627776 = (-50190963769 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G014082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G014082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS004G014082Y * q11EdgeS004G014082P05AtanValue.hi))) = q11EdgeS004G014082P05.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G014082P05.l.lo = N3.frac (806083885499) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (806083885499 : Int) * 2199023255552 = (806083885499 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G014082P05LogValue.lo) = q11EdgeS004G014082P05.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G014082P05.l.hi = N3.frac (806083885501) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (806083885501 : Int) * 2199023255552 = (806083885501 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G014082P05LogValue.hi) = q11EdgeS004G014082P05.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G014082P05.a.lo = N3.frac (580714165349) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (580714165349 : Int) * 549755813888 = (580714165349 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS004G014082P05AtanValue.lo = q11EdgeS004G014082P05.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G014082P05.a.hi = N3.frac (290357082675) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (290357082675 : Int) * 274877906944 = (290357082675 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS004G014082P05AtanValue.hi = q11EdgeS004G014082P05.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G014082P05_exact : edge (q11EdgeS004G014082X - pinnedEdge 5) q11EdgeS004G014082Y = q11EdgeS004G014082P05 := by
  rw [q11EdgeS004G014082P05U_exact]
  exact q11EdgeS004G014082P05AtU_exact

end Li2Lean.P0.Q11Data
end
