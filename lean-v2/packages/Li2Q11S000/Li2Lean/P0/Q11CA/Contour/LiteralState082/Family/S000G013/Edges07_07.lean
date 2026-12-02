/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S000G013.Coordinates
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
def q11EdgeS000G013082P07U : Rat := ((2001973862873868307 : Rat) / 1562667532250730625)
def q11EdgeS000G013082P07LogArgument : Rat := ((4009272091186456298905935335979046249 : Rat) / 2441929816350588237994000846312890625)
def q11EdgeS000G013082P07AtanArgument : Rat := ((2001973862873868307 : Rat) / 37050554062500000)
theorem q11EdgeS000G013082P07U_exact : q11EdgeS000G013082X - pinnedEdge 7 = q11EdgeS000G013082P07U := by
  have hBridge1 : q11EdgeS000G013082X = N3.frac (30079798693247522081) (12501340258005845000) := rfl
  have hBridge2 : pinnedEdge 7 = N3.frac (36) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (12501340258005845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1562667532250730625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((30079798693247522081 : Int) * 32 - (36 : Int) * 12501340258005845000) * (1562667532250730625 : Int) = (2001973862873868307 : Int) * 12501340258005845000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G013082X - pinnedEdge 7) = N3.frac (2001973862873868307) (1562667532250730625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G013082P07U = N3.frac (2001973862873868307) (1562667532250730625) := rfl
  have hInt9 : (1562667532250730625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1562667532250730625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2001973862873868307 : Int) * 1562667532250730625 = (2001973862873868307 : Int) * 1562667532250730625 := rfl
  have hBridge12 : (q11EdgeS000G013082X - pinnedEdge 7) = q11EdgeS000G013082P07U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G013082P07LogArgument_exact : q11EdgeS000G013082P07U ^ 2 + q11EdgeS000G013082Y ^ 2 = q11EdgeS000G013082P07LogArgument := by
  have hBridge1 : q11EdgeS000G013082P07U = N3.frac (2001973862873868307) (1562667532250730625) := rfl
  have hInt2 : (1562667532250730625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1562667532250730625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2441929816350588237994000846312890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2001973862873868307 : Int) * (2001973862873868307 : Int) * (2441929816350588237994000846312890625 : Int) = (4007899347630118063652029085979046249 : Int) * 1562667532250730625 * 1562667532250730625 := rfl
  have hBridge6 : (q11EdgeS000G013082P07U * q11EdgeS000G013082P07U) = N3.frac (4007899347630118063652029085979046249) (2441929816350588237994000846312890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G013082P07U ^ 2) = (q11EdgeS000G013082P07U * q11EdgeS000G013082P07U) := pow_two q11EdgeS000G013082P07U
  have hBridge8 : (q11EdgeS000G013082P07U ^ 2) = N3.frac (4007899347630118063652029085979046249) (2441929816350588237994000846312890625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G013082Y = N3.frac (59280886500000) (2500268051601169) := rfl
  have hInt10 : (2500268051601169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2500268051601169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6251340329857505889264642166561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (59280886500000 : Int) * (59280886500000 : Int) * (6251340329857505889264642166561 : Int) = (3514223504225882250000000000 : Int) * 2500268051601169 * 2500268051601169 := rfl
  have hBridge14 : (q11EdgeS000G013082Y * q11EdgeS000G013082Y) = N3.frac (3514223504225882250000000000) (6251340329857505889264642166561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G013082Y ^ 2) = (q11EdgeS000G013082Y * q11EdgeS000G013082Y) := pow_two q11EdgeS000G013082Y
  have hBridge16 : (q11EdgeS000G013082Y ^ 2) = N3.frac (3514223504225882250000000000) (6251340329857505889264642166561) := hBridge15.trans hBridge14
  have hInt17 : (2441929816350588237994000846312890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6251340329857505889264642166561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2441929816350588237994000846312890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((4007899347630118063652029085979046249 : Int) * 6251340329857505889264642166561 + (3514223504225882250000000000 : Int) * 2441929816350588237994000846312890625) * (2441929816350588237994000846312890625 : Int) = (4009272091186456298905935335979046249 : Int) * 2441929816350588237994000846312890625 * 6251340329857505889264642166561 := rfl
  have hBridge21 : ((q11EdgeS000G013082P07U ^ 2) + (q11EdgeS000G013082Y ^ 2)) = N3.frac (4009272091186456298905935335979046249) (2441929816350588237994000846312890625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G013082P07LogArgument = N3.frac (4009272091186456298905935335979046249) (2441929816350588237994000846312890625) := rfl
  have hInt23 : (2441929816350588237994000846312890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2441929816350588237994000846312890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4009272091186456298905935335979046249 : Int) * 2441929816350588237994000846312890625 = (4009272091186456298905935335979046249 : Int) * 2441929816350588237994000846312890625 := rfl
  have hBridge26 : ((q11EdgeS000G013082P07U ^ 2) + (q11EdgeS000G013082Y ^ 2)) = q11EdgeS000G013082P07LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G013082P07AtanArgument_exact : q11EdgeS000G013082P07U / q11EdgeS000G013082Y = q11EdgeS000G013082P07AtanArgument := by
  have hBridge1 : q11EdgeS000G013082P07U = N3.frac (2001973862873868307) (1562667532250730625) := rfl
  have hBridge2 : q11EdgeS000G013082Y = N3.frac (59280886500000) (2500268051601169) := rfl
  have hInt3 : (1562667532250730625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2500268051601169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (37050554062500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (59280886500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2001973862873868307 : Int) * 2500268051601169 * (37050554062500000 : Int) = (2001973862873868307 : Int) * 1562667532250730625 * (59280886500000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G013082P07U / q11EdgeS000G013082Y) = N3.frac (2001973862873868307) (37050554062500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G013082P07AtanArgument = N3.frac (2001973862873868307) (37050554062500000) := rfl
  have hInt10 : (37050554062500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (37050554062500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2001973862873868307 : Int) * 37050554062500000 = (2001973862873868307 : Int) * 37050554062500000 := rfl
  have hBridge13 : (q11EdgeS000G013082P07U / q11EdgeS000G013082Y) = q11EdgeS000G013082P07AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G013082P07LogK : Int := 1
def q11EdgeS000G013082P07LogDown : Rat := ((451307123331 : Rat) / 549755813888)
def q11EdgeS000G013082P07LogUp : Rat := ((902614246663 : Rat) / 1099511627776)
def q11EdgeS000G013082P07LogY : Rat := ((-98448690557 : Rat) / 1001062937219)
theorem q11EdgeS000G013082P07LogK_exact : logRed q11EdgeS000G013082P07LogArgument = q11EdgeS000G013082P07LogK := by
  have hBridge1 : q11EdgeS000G013082P07LogArgument = N3.frac (4009272091186456298905935335979046249) (2441929816350588237994000846312890625) := rfl
  have hInt2 : (2441929816350588237994000846312890625 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (720438868009807951071713774977984999 : Int) * 4009272091186456298905935335979046249 + (-1182849493698549843011104552988140734 : Int) * 2441929816350588237994000846312890625 = 1 := rfl
  have hBridge4 : q11EdgeS000G013082P07LogArgument.num = (4009272091186456298905935335979046249 : Int) ∧ q11EdgeS000G013082P07LogArgument.den = (2441929816350588237994000846312890625 : Nat) := N3.canonical hInt2 (720438868009807951071713774977984999) (-1182849493698549843011104552988140734) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 121 ≤ 4009272091186456298905935335979046249 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (4009272091186456298905935335979046249 : Nat) < 2 ^ (121 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 4009272091186456298905935335979046249 = 121 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 120 ≤ 2441929816350588237994000846312890625 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (2441929816350588237994000846312890625 : Nat) < 2 ^ (120 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 2441929816350588237994000846312890625 = 120 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (2441929816350588237994000846312890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4883859632701176475988001692625781250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4009272091186456298905935335979046249 : Int) * 1 * (4883859632701176475988001692625781250 : Int) = (4009272091186456298905935335979046249 : Int) * 2441929816350588237994000846312890625 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS000G013082P07LogArgument / pow2z (1 : Int)) = N3.frac (4009272091186456298905935335979046249) (4883859632701176475988001692625781250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (4883859632701176475988001692625781250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4883859632701176475988001692625781249 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (4009272091186456298905935335979046249 : Int) * 3 ≤ (4 : Int) * 4883859632701176475988001692625781250 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7507622257245337007234200762565986253 rfl
  have hBridge42 : (q11EdgeS000G013082P07LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (4883859632701176475988001692625781250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4883859632701176475988001692625781249 rfl
  have hInt45 : (2 : Int) * 4883859632701176475988001692625781250 ≤ (4009272091186456298905935335979046249 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2260097008157015944741802622685576247 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G013082P07LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (121 : Int) - 120 = 1 := rfl
  have he : (Nat.log2 q11EdgeS000G013082P07LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G013082P07LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 4009272091186456298905935335979046249 : Int) - (Nat.log2 2441929816350588237994000846312890625 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G013082P07LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS000G013082P07LogDown_exact : rdn (q11EdgeS000G013082P07LogArgument / pow2z q11EdgeS000G013082P07LogK) = q11EdgeS000G013082P07LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G013082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G013082P07LogK]
  have hBridge8 : pow2z q11EdgeS000G013082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G013082P07LogArgument = N3.frac (4009272091186456298905935335979046249) (2441929816350588237994000846312890625) := rfl
  have hInt10 : (2441929816350588237994000846312890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4883859632701176475988001692625781250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4009272091186456298905935335979046249 : Int) * 1 * (4883859632701176475988001692625781250 : Int) = (4009272091186456298905935335979046249 : Int) * 2441929816350588237994000846312890625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G013082P07LogArgument / pow2z q11EdgeS000G013082P07LogK) = N3.frac (4009272091186456298905935335979046249) (4883859632701176475988001692625781250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (4883859632701176475988001692625781250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (902614246662 : Int) * 4883859632701176475988001692625781250 ≤ (4009272091186456298905935335979046249 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3783643300127289229918176218022324724 rfl
  have hInt18 : (4009272091186456298905935335979046249 : Int) * 1099511627776 < ((902614246662 : Int)+1) * 4883859632701176475988001692625781250 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1100216332573887246069825474603456525 rfl
  have hBridge19 : (rdn (q11EdgeS000G013082P07LogArgument / pow2z q11EdgeS000G013082P07LogK)) = N3.frac (902614246662) 1099511627776 := root129_rdn_cert (902614246662 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G013082P07LogDown = N3.frac (451307123331) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (902614246662 : Int) * 549755813888 = (451307123331 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G013082P07LogArgument / pow2z q11EdgeS000G013082P07LogK)) = q11EdgeS000G013082P07LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G013082P07LogUp_exact : rup (q11EdgeS000G013082P07LogArgument / pow2z q11EdgeS000G013082P07LogK) = q11EdgeS000G013082P07LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G013082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G013082P07LogK]
  have hBridge8 : pow2z q11EdgeS000G013082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G013082P07LogArgument = N3.frac (4009272091186456298905935335979046249) (2441929816350588237994000846312890625) := rfl
  have hInt10 : (2441929816350588237994000846312890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4883859632701176475988001692625781250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4009272091186456298905935335979046249 : Int) * 1 * (4883859632701176475988001692625781250 : Int) = (4009272091186456298905935335979046249 : Int) * 2441929816350588237994000846312890625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G013082P07LogArgument / pow2z q11EdgeS000G013082P07LogK) = N3.frac (4009272091186456298905935335979046249) (4883859632701176475988001692625781250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (4883859632701176475988001692625781250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((902614246663 : Int)-1) * 4883859632701176475988001692625781250 < (4009272091186456298905935335979046249 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3783643300127289229918176218022324723 rfl
  have hInt18 : (4009272091186456298905935335979046249 : Int) * 1099511627776 ≤ (902614246663 : Int) * 4883859632701176475988001692625781250 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1100216332573887246069825474603456526 rfl
  have hBridge19 : (rup (q11EdgeS000G013082P07LogArgument / pow2z q11EdgeS000G013082P07LogK)) = N3.frac (902614246663) 1099511627776 := root129_rup_cert (902614246663 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G013082P07LogUp = N3.frac (902614246663) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (902614246663 : Int) * 1099511627776 = (902614246663 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G013082P07LogArgument / pow2z q11EdgeS000G013082P07LogK)) = q11EdgeS000G013082P07LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G013082P07LogY_exact : logCoordinate q11EdgeS000G013082P07LogDown = q11EdgeS000G013082P07LogY := by
  have hBridge1 : q11EdgeS000G013082P07LogDown = N3.frac (451307123331) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((451307123331 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-98448690557 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS000G013082P07LogDown - (1 : Rat)) = N3.frac (-98448690557) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((451307123331 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1001062937219 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS000G013082P07LogDown + (1 : Rat)) = N3.frac (1001062937219) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1001062937219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1001062937219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-98448690557 : Int) * 549755813888 * (1001062937219 : Int) = (-98448690557 : Int) * 549755813888 * (1001062937219 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G013082P07LogDown - (1 : Rat)) / (q11EdgeS000G013082P07LogDown + (1 : Rat))) = N3.frac (-98448690557) (1001062937219) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G013082P07LogDown = ((q11EdgeS000G013082P07LogDown - (1 : Rat)) / (q11EdgeS000G013082P07LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G013082P07LogDown = N3.frac (-98448690557) (1001062937219) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G013082P07LogY = N3.frac (-98448690557) (1001062937219) := rfl
  have hInt23 : (1001062937219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1001062937219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-98448690557 : Int) * 1001062937219 = (-98448690557 : Int) * 1001062937219 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G013082P07LogDown = q11EdgeS000G013082P07LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G013082P07LogH0 : Rat := ((501909055630620368658996658467954910455930431900280946341887017501774243740585507794966120131160332263519677598379431984724 : Rat) / 500286777789467204248777451973866719831508446907786123061012935864671139855914241911002555876698168004459993376272643671495)
def q11EdgeS000G013082P07LogH1 : Rat := ((167380687762006879771828134010554163380677961752442628670290171602490447305141818325847368252562021 : Rat) / 499224924242150692691976011721789974394230693744368959935762230676503272915044264427276596329673295)
def q11EdgeS000G013082P07LogH2 : Rat := ((100326575196530601159461186798349306091378902803099836040262568158428611744 : Rat) / 498165324468081858594742442020714395087918726254789720524822943928748627095)
def q11EdgeS000G013082P07LogH3 : Rat := ((100175395322561594204530469756614476743167190932895 : Rat) / 695951163157110185779710749687148239803760958538053)
def q11EdgeS000G013082P07LogH4 : Rat := ((11110626349060338358725812 : Rat) / 99210573423079622009942139)
def q11EdgeS000G013082P07LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G013082P07LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G013082P07LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G013082P07LogP1 : Rat := ((9692144672387940970249 : Rat) / 1002127004273531535453961)
def q11EdgeS000G013082P07LogP2 : Rat := ((93937668350497947599849209923053735503122001 : Rat) / 1004258532694242692322814934613489523526350589521)
def q11EdgeS000G013082P07LogP3 : Rat := ((910457471839823981579634661153303455829926686142173639236558348249 : Rat) / 1006394594885013855746954428324675545632159042938969132373379684704542681)
def q11EdgeS000G013082P07LogP4 : Rat := ((8824285535128143795480875135334897238727974161229670946177991286961927620579217890244001 : Rat) / 1008535200489193318569648508528868635139859987362361535223762082174754086697059120055104235009441)
def q11EdgeS000G013082P07LogP5 : Rat := ((85526252036922209616871649897398643329530286042456665503997857521377765652760382613506288799819508539291726249 : Rat) / 1010680359170640816664196872674478221881835246278355804163662496696305333042250993759601122983228622231232309851055845801)
def q11EdgeS000G013082P07LogP6 : Rat := ((828932808028963878413593837431427754027633573123426607356200170698394814905926697106764021885856024299619989096739068348295161366001 : Rat) / 1012830080613771156860911062124718953656235857246118643687863334106243034428066411030816369081750860979061219584471828221109487688965997350667761)
theorem q11EdgeS000G013082P07LogH6_exact : hsum (q11EdgeS000G013082P07LogY ^ 2) 6 0 = q11EdgeS000G013082P07LogH6 := by
  have hBridge1 : q11EdgeS000G013082P07LogY = N3.frac (-98448690557) (1001062937219) := rfl
  have hInt2 : (1001062937219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1001062937219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1002127004273531535453961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-98448690557 : Int) * (-98448690557 : Int) * (1002127004273531535453961 : Int) = (9692144672387940970249 : Int) * 1001062937219 * 1001062937219 := rfl
  have hBridge6 : (q11EdgeS000G013082P07LogY * q11EdgeS000G013082P07LogY) = N3.frac (9692144672387940970249) (1002127004273531535453961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G013082P07LogY ^ 2) = (q11EdgeS000G013082P07LogY * q11EdgeS000G013082P07LogY) := pow_two q11EdgeS000G013082P07LogY
  have hBridge8 : (q11EdgeS000G013082P07LogY ^ 2) = N3.frac (9692144672387940970249) (1002127004273531535453961) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G013082P07LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G013082P07LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G013082P07LogH5_exact : hsum (q11EdgeS000G013082P07LogY ^ 2) 5 1 = q11EdgeS000G013082P07LogH5 := by
  have hBridge1 : q11EdgeS000G013082P07LogY = N3.frac (-98448690557) (1001062937219) := rfl
  have hInt2 : (1001062937219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1001062937219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1002127004273531535453961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-98448690557 : Int) * (-98448690557 : Int) * (1002127004273531535453961 : Int) = (9692144672387940970249 : Int) * 1001062937219 * 1001062937219 := rfl
  have hBridge6 : (q11EdgeS000G013082P07LogY * q11EdgeS000G013082P07LogY) = N3.frac (9692144672387940970249) (1002127004273531535453961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G013082P07LogY ^ 2) = (q11EdgeS000G013082P07LogY * q11EdgeS000G013082P07LogY) := pow_two q11EdgeS000G013082P07LogY
  have hBridge8 : (q11EdgeS000G013082P07LogY ^ 2) = N3.frac (9692144672387940970249) (1002127004273531535453961) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G013082P07LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G013082P07LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1002127004273531535453961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9692144672387940970249 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1002127004273531535453961 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G013082P07LogY ^ 2) * q11EdgeS000G013082P07LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G013082P07LogY ^ 2) * q11EdgeS000G013082P07LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G013082P07LogY ^ 2) * q11EdgeS000G013082P07LogH6)) = q11EdgeS000G013082P07LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G013082P07LogY ^ 2) 5 0 q11EdgeS000G013082P07LogH6 q11EdgeS000G013082P07LogH5 q11EdgeS000G013082P07LogH6_exact hBridge32
theorem q11EdgeS000G013082P07LogH4_exact : hsum (q11EdgeS000G013082P07LogY ^ 2) 4 2 = q11EdgeS000G013082P07LogH4 := by
  have hBridge1 : q11EdgeS000G013082P07LogY = N3.frac (-98448690557) (1001062937219) := rfl
  have hInt2 : (1001062937219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1001062937219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1002127004273531535453961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-98448690557 : Int) * (-98448690557 : Int) * (1002127004273531535453961 : Int) = (9692144672387940970249 : Int) * 1001062937219 * 1001062937219 := rfl
  have hBridge6 : (q11EdgeS000G013082P07LogY * q11EdgeS000G013082P07LogY) = N3.frac (9692144672387940970249) (1002127004273531535453961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G013082P07LogY ^ 2) = (q11EdgeS000G013082P07LogY * q11EdgeS000G013082P07LogY) := pow_two q11EdgeS000G013082P07LogY
  have hBridge8 : (q11EdgeS000G013082P07LogY ^ 2) = N3.frac (9692144672387940970249) (1002127004273531535453961) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G013082P07LogH4 = N3.frac (11110626349060338358725812) (99210573423079622009942139) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G013082P07LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1002127004273531535453961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (11023397047008846889993571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9692144672387940970249 : Int) * (1 : Int) * (11023397047008846889993571 : Int) = (9692144672387940970249 : Int) * 1002127004273531535453961 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G013082P07LogY ^ 2) * q11EdgeS000G013082P07LogH5) = N3.frac (9692144672387940970249) (11023397047008846889993571) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (11023397047008846889993571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (99210573423079622009942139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 11023397047008846889993571 + (9692144672387940970249 : Int) * 9) * (99210573423079622009942139 : Int) = (11110626349060338358725812 : Int) * 9 * 11023397047008846889993571 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G013082P07LogY ^ 2) * q11EdgeS000G013082P07LogH5)) = N3.frac (11110626349060338358725812) (99210573423079622009942139) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (99210573423079622009942139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (99210573423079622009942139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11110626349060338358725812 : Int) * 99210573423079622009942139 = (11110626349060338358725812 : Int) * 99210573423079622009942139 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G013082P07LogY ^ 2) * q11EdgeS000G013082P07LogH5)) = q11EdgeS000G013082P07LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G013082P07LogY ^ 2) 4 1 q11EdgeS000G013082P07LogH5 q11EdgeS000G013082P07LogH4 q11EdgeS000G013082P07LogH5_exact hBridge32
theorem q11EdgeS000G013082P07LogH3_exact : hsum (q11EdgeS000G013082P07LogY ^ 2) 3 3 = q11EdgeS000G013082P07LogH3 := by
  have hBridge1 : q11EdgeS000G013082P07LogY = N3.frac (-98448690557) (1001062937219) := rfl
  have hInt2 : (1001062937219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1001062937219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1002127004273531535453961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-98448690557 : Int) * (-98448690557 : Int) * (1002127004273531535453961 : Int) = (9692144672387940970249 : Int) * 1001062937219 * 1001062937219 := rfl
  have hBridge6 : (q11EdgeS000G013082P07LogY * q11EdgeS000G013082P07LogY) = N3.frac (9692144672387940970249) (1002127004273531535453961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G013082P07LogY ^ 2) = (q11EdgeS000G013082P07LogY * q11EdgeS000G013082P07LogY) := pow_two q11EdgeS000G013082P07LogY
  have hBridge8 : (q11EdgeS000G013082P07LogY ^ 2) = N3.frac (9692144672387940970249) (1002127004273531535453961) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G013082P07LogH3 = N3.frac (100175395322561594204530469756614476743167190932895) (695951163157110185779710749687148239803760958538053) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G013082P07LogH4 = N3.frac (11110626349060338358725812) (99210573423079622009942139) := rfl
  have hInt19 : (1002127004273531535453961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (99210573423079622009942139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (99421594736730026539958678526735462829108708362579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9692144672387940970249 : Int) * (11110626349060338358725812 : Int) * (99421594736730026539958678526735462829108708362579 : Int) = (107685797975938237795970175697001987722640367188 : Int) * 1002127004273531535453961 * 99210573423079622009942139 := rfl
  have hBridge23 : ((q11EdgeS000G013082P07LogY ^ 2) * q11EdgeS000G013082P07LogH4) = N3.frac (107685797975938237795970175697001987722640367188) (99421594736730026539958678526735462829108708362579) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (99421594736730026539958678526735462829108708362579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (695951163157110185779710749687148239803760958538053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 99421594736730026539958678526735462829108708362579 + (107685797975938237795970175697001987722640367188 : Int) * 7) * (695951163157110185779710749687148239803760958538053 : Int) = (100175395322561594204530469756614476743167190932895 : Int) * 7 * 99421594736730026539958678526735462829108708362579 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G013082P07LogY ^ 2) * q11EdgeS000G013082P07LogH4)) = N3.frac (100175395322561594204530469756614476743167190932895) (695951163157110185779710749687148239803760958538053) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (695951163157110185779710749687148239803760958538053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (695951163157110185779710749687148239803760958538053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (100175395322561594204530469756614476743167190932895 : Int) * 695951163157110185779710749687148239803760958538053 = (100175395322561594204530469756614476743167190932895 : Int) * 695951163157110185779710749687148239803760958538053 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G013082P07LogY ^ 2) * q11EdgeS000G013082P07LogH4)) = q11EdgeS000G013082P07LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G013082P07LogY ^ 2) 3 2 q11EdgeS000G013082P07LogH4 q11EdgeS000G013082P07LogH3 q11EdgeS000G013082P07LogH4_exact hBridge32
theorem q11EdgeS000G013082P07LogH2_exact : hsum (q11EdgeS000G013082P07LogY ^ 2) 2 4 = q11EdgeS000G013082P07LogH2 := by
  have hBridge1 : q11EdgeS000G013082P07LogY = N3.frac (-98448690557) (1001062937219) := rfl
  have hInt2 : (1001062937219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1001062937219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1002127004273531535453961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-98448690557 : Int) * (-98448690557 : Int) * (1002127004273531535453961 : Int) = (9692144672387940970249 : Int) * 1001062937219 * 1001062937219 := rfl
  have hBridge6 : (q11EdgeS000G013082P07LogY * q11EdgeS000G013082P07LogY) = N3.frac (9692144672387940970249) (1002127004273531535453961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G013082P07LogY ^ 2) = (q11EdgeS000G013082P07LogY * q11EdgeS000G013082P07LogY) := pow_two q11EdgeS000G013082P07LogY
  have hBridge8 : (q11EdgeS000G013082P07LogY ^ 2) = N3.frac (9692144672387940970249) (1002127004273531535453961) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G013082P07LogH2 = N3.frac (100326575196530601159461186798349306091378902803099836040262568158428611744) (498165324468081858594742442020714395087918726254789720524822943928748627095) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G013082P07LogH3 = N3.frac (100175395322561594204530469756614476743167190932895) (695951163157110185779710749687148239803760958538053) := rfl
  have hInt19 : (1002127004273531535453961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (695951163157110185779710749687148239803760958538053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (99633064893616371718948488404142879017583745250957944104964588785749725419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9692144672387940970249 : Int) * (100175395322561594204530469756614476743167190932895 : Int) * (99633064893616371718948488404142879017583745250957944104964588785749725419 : Int) = (138702060582845888102539678841285414759031510428378387059595874535777265 : Int) * 1002127004273531535453961 * 695951163157110185779710749687148239803760958538053 := rfl
  have hBridge23 : ((q11EdgeS000G013082P07LogY ^ 2) * q11EdgeS000G013082P07LogH3) = N3.frac (138702060582845888102539678841285414759031510428378387059595874535777265) (99633064893616371718948488404142879017583745250957944104964588785749725419) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (99633064893616371718948488404142879017583745250957944104964588785749725419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (498165324468081858594742442020714395087918726254789720524822943928748627095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 99633064893616371718948488404142879017583745250957944104964588785749725419 + (138702060582845888102539678841285414759031510428378387059595874535777265 : Int) * 5) * (498165324468081858594742442020714395087918726254789720524822943928748627095 : Int) = (100326575196530601159461186798349306091378902803099836040262568158428611744 : Int) * 5 * 99633064893616371718948488404142879017583745250957944104964588785749725419 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G013082P07LogY ^ 2) * q11EdgeS000G013082P07LogH3)) = N3.frac (100326575196530601159461186798349306091378902803099836040262568158428611744) (498165324468081858594742442020714395087918726254789720524822943928748627095) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (498165324468081858594742442020714395087918726254789720524822943928748627095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (498165324468081858594742442020714395087918726254789720524822943928748627095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (100326575196530601159461186798349306091378902803099836040262568158428611744 : Int) * 498165324468081858594742442020714395087918726254789720524822943928748627095 = (100326575196530601159461186798349306091378902803099836040262568158428611744 : Int) * 498165324468081858594742442020714395087918726254789720524822943928748627095 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G013082P07LogY ^ 2) * q11EdgeS000G013082P07LogH3)) = q11EdgeS000G013082P07LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G013082P07LogY ^ 2) 2 3 q11EdgeS000G013082P07LogH3 q11EdgeS000G013082P07LogH2 q11EdgeS000G013082P07LogH3_exact hBridge32
theorem q11EdgeS000G013082P07LogH1_exact : hsum (q11EdgeS000G013082P07LogY ^ 2) 1 5 = q11EdgeS000G013082P07LogH1 := by
  have hBridge1 : q11EdgeS000G013082P07LogY = N3.frac (-98448690557) (1001062937219) := rfl
  have hInt2 : (1001062937219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1001062937219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1002127004273531535453961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-98448690557 : Int) * (-98448690557 : Int) * (1002127004273531535453961 : Int) = (9692144672387940970249 : Int) * 1001062937219 * 1001062937219 := rfl
  have hBridge6 : (q11EdgeS000G013082P07LogY * q11EdgeS000G013082P07LogY) = N3.frac (9692144672387940970249) (1002127004273531535453961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G013082P07LogY ^ 2) = (q11EdgeS000G013082P07LogY * q11EdgeS000G013082P07LogY) := pow_two q11EdgeS000G013082P07LogY
  have hBridge8 : (q11EdgeS000G013082P07LogY ^ 2) = N3.frac (9692144672387940970249) (1002127004273531535453961) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G013082P07LogH1 = N3.frac (167380687762006879771828134010554163380677961752442628670290171602490447305141818325847368252562021) (499224924242150692691976011721789974394230693744368959935762230676503272915044264427276596329673295) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G013082P07LogH2 = N3.frac (100326575196530601159461186798349306091378902803099836040262568158428611744) (498165324468081858594742442020714395087918726254789720524822943928748627095) := rfl
  have hInt19 : (1002127004273531535453961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (498165324468081858594742442020714395087918726254789720524822943928748627095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (499224924242150692691976011721789974394230693744368959935762230676503272915044264427276596329673295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9692144672387940970249 : Int) * (100326575196530601159461186798349306091378902803099836040262568158428611744 : Int) * (499224924242150692691976011721789974394230693744368959935762230676503272915044264427276596329673295 : Int) = (972379681289982207836130103290838582601063837652975358369428043656023000127063516755169476004256 : Int) * 1002127004273531535453961 * 498165324468081858594742442020714395087918726254789720524822943928748627095 := rfl
  have hBridge23 : ((q11EdgeS000G013082P07LogY ^ 2) * q11EdgeS000G013082P07LogH2) = N3.frac (972379681289982207836130103290838582601063837652975358369428043656023000127063516755169476004256) (499224924242150692691976011721789974394230693744368959935762230676503272915044264427276596329673295) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (499224924242150692691976011721789974394230693744368959935762230676503272915044264427276596329673295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (499224924242150692691976011721789974394230693744368959935762230676503272915044264427276596329673295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 499224924242150692691976011721789974394230693744368959935762230676503272915044264427276596329673295 + (972379681289982207836130103290838582601063837652975358369428043656023000127063516755169476004256 : Int) * 3) * (499224924242150692691976011721789974394230693744368959935762230676503272915044264427276596329673295 : Int) = (167380687762006879771828134010554163380677961752442628670290171602490447305141818325847368252562021 : Int) * 3 * 499224924242150692691976011721789974394230693744368959935762230676503272915044264427276596329673295 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G013082P07LogY ^ 2) * q11EdgeS000G013082P07LogH2)) = N3.frac (167380687762006879771828134010554163380677961752442628670290171602490447305141818325847368252562021) (499224924242150692691976011721789974394230693744368959935762230676503272915044264427276596329673295) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (499224924242150692691976011721789974394230693744368959935762230676503272915044264427276596329673295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (499224924242150692691976011721789974394230693744368959935762230676503272915044264427276596329673295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (167380687762006879771828134010554163380677961752442628670290171602490447305141818325847368252562021 : Int) * 499224924242150692691976011721789974394230693744368959935762230676503272915044264427276596329673295 = (167380687762006879771828134010554163380677961752442628670290171602490447305141818325847368252562021 : Int) * 499224924242150692691976011721789974394230693744368959935762230676503272915044264427276596329673295 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G013082P07LogY ^ 2) * q11EdgeS000G013082P07LogH2)) = q11EdgeS000G013082P07LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G013082P07LogY ^ 2) 1 4 q11EdgeS000G013082P07LogH2 q11EdgeS000G013082P07LogH1 q11EdgeS000G013082P07LogH2_exact hBridge32
theorem q11EdgeS000G013082P07LogH0_exact : hsum (q11EdgeS000G013082P07LogY ^ 2) 0 6 = q11EdgeS000G013082P07LogH0 := by
  have hBridge1 : q11EdgeS000G013082P07LogY = N3.frac (-98448690557) (1001062937219) := rfl
  have hInt2 : (1001062937219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1001062937219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1002127004273531535453961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-98448690557 : Int) * (-98448690557 : Int) * (1002127004273531535453961 : Int) = (9692144672387940970249 : Int) * 1001062937219 * 1001062937219 := rfl
  have hBridge6 : (q11EdgeS000G013082P07LogY * q11EdgeS000G013082P07LogY) = N3.frac (9692144672387940970249) (1002127004273531535453961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G013082P07LogY ^ 2) = (q11EdgeS000G013082P07LogY * q11EdgeS000G013082P07LogY) := pow_two q11EdgeS000G013082P07LogY
  have hBridge8 : (q11EdgeS000G013082P07LogY ^ 2) = N3.frac (9692144672387940970249) (1002127004273531535453961) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G013082P07LogH0 = N3.frac (501909055630620368658996658467954910455930431900280946341887017501774243740585507794966120131160332263519677598379431984724) (500286777789467204248777451973866719831508446907786123061012935864671139855914241911002555876698168004459993376272643671495) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G013082P07LogH1 = N3.frac (167380687762006879771828134010554163380677961752442628670290171602490447305141818325847368252562021) (499224924242150692691976011721789974394230693744368959935762230676503272915044264427276596329673295) := rfl
  have hInt19 : (1002127004273531535453961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (499224924242150692691976011721789974394230693744368959935762230676503272915044264427276596329673295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (500286777789467204248777451973866719831508446907786123061012935864671139855914241911002555876698168004459993376272643671495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9692144672387940970249 : Int) * (167380687762006879771828134010554163380677961752442628670290171602490447305141818325847368252562021 : Int) * (500286777789467204248777451973866719831508446907786123061012935864671139855914241911002555876698168004459993376272643671495 : Int) = (1622277841153164410219206494088190624421984992494823280874081637103103884671265883963564254462164259059684222106788313229 : Int) * 1002127004273531535453961 * 499224924242150692691976011721789974394230693744368959935762230676503272915044264427276596329673295 := rfl
  have hBridge23 : ((q11EdgeS000G013082P07LogY ^ 2) * q11EdgeS000G013082P07LogH1) = N3.frac (1622277841153164410219206494088190624421984992494823280874081637103103884671265883963564254462164259059684222106788313229) (500286777789467204248777451973866719831508446907786123061012935864671139855914241911002555876698168004459993376272643671495) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (500286777789467204248777451973866719831508446907786123061012935864671139855914241911002555876698168004459993376272643671495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (500286777789467204248777451973866719831508446907786123061012935864671139855914241911002555876698168004459993376272643671495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 500286777789467204248777451973866719831508446907786123061012935864671139855914241911002555876698168004459993376272643671495 + (1622277841153164410219206494088190624421984992494823280874081637103103884671265883963564254462164259059684222106788313229 : Int) * 1) * (500286777789467204248777451973866719831508446907786123061012935864671139855914241911002555876698168004459993376272643671495 : Int) = (501909055630620368658996658467954910455930431900280946341887017501774243740585507794966120131160332263519677598379431984724 : Int) * 1 * 500286777789467204248777451973866719831508446907786123061012935864671139855914241911002555876698168004459993376272643671495 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G013082P07LogY ^ 2) * q11EdgeS000G013082P07LogH1)) = N3.frac (501909055630620368658996658467954910455930431900280946341887017501774243740585507794966120131160332263519677598379431984724) (500286777789467204248777451973866719831508446907786123061012935864671139855914241911002555876698168004459993376272643671495) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (500286777789467204248777451973866719831508446907786123061012935864671139855914241911002555876698168004459993376272643671495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (500286777789467204248777451973866719831508446907786123061012935864671139855914241911002555876698168004459993376272643671495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (501909055630620368658996658467954910455930431900280946341887017501774243740585507794966120131160332263519677598379431984724 : Int) * 500286777789467204248777451973866719831508446907786123061012935864671139855914241911002555876698168004459993376272643671495 = (501909055630620368658996658467954910455930431900280946341887017501774243740585507794966120131160332263519677598379431984724 : Int) * 500286777789467204248777451973866719831508446907786123061012935864671139855914241911002555876698168004459993376272643671495 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G013082P07LogY ^ 2) * q11EdgeS000G013082P07LogH1)) = q11EdgeS000G013082P07LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G013082P07LogY ^ 2) 0 5 q11EdgeS000G013082P07LogH1 q11EdgeS000G013082P07LogH0 q11EdgeS000G013082P07LogH1_exact hBridge32
theorem q11EdgeS000G013082P07LogP0_exact : (q11EdgeS000G013082P07LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G013082P07LogP0 := by
  have hBridge1 : q11EdgeS000G013082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G013082P07LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G013082P07LogP1_exact : (q11EdgeS000G013082P07LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G013082P07LogP1 := by
  have hBridge1 : q11EdgeS000G013082P07LogP1 = N3.frac (9692144672387940970249) (1002127004273531535453961) := rfl
  have hBridge2 : q11EdgeS000G013082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G013082P07LogY = N3.frac (-98448690557) (1001062937219) := rfl
  have hInt4 : (1001062937219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1001062937219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1002127004273531535453961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-98448690557 : Int) * (-98448690557 : Int) * (1002127004273531535453961 : Int) = (9692144672387940970249 : Int) * 1001062937219 * 1001062937219 := rfl
  have hBridge8 : (q11EdgeS000G013082P07LogY * q11EdgeS000G013082P07LogY) = N3.frac (9692144672387940970249) (1002127004273531535453961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G013082P07LogY ^ 2) = (q11EdgeS000G013082P07LogY * q11EdgeS000G013082P07LogY) := pow_two q11EdgeS000G013082P07LogY
  have hBridge10 : (q11EdgeS000G013082P07LogY ^ 2) = N3.frac (9692144672387940970249) (1002127004273531535453961) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1002127004273531535453961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1002127004273531535453961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (9692144672387940970249 : Int) * (1002127004273531535453961 : Int) = (9692144672387940970249 : Int) * 1 * 1002127004273531535453961 := rfl
  have hBridge15 : (q11EdgeS000G013082P07LogP0 * (q11EdgeS000G013082P07LogY ^ 2)) = N3.frac (9692144672387940970249) (1002127004273531535453961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1002127004273531535453961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1002127004273531535453961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9692144672387940970249 : Int) * 1002127004273531535453961 = (9692144672387940970249 : Int) * 1002127004273531535453961 := rfl
  have hBridge19 : (q11EdgeS000G013082P07LogP0 * (q11EdgeS000G013082P07LogY ^ 2)) = q11EdgeS000G013082P07LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G013082P07LogY ^ 2) 0 q11EdgeS000G013082P07LogP0 q11EdgeS000G013082P07LogP1 q11EdgeS000G013082P07LogP0_exact hBridge19
theorem q11EdgeS000G013082P07LogP2_exact : (q11EdgeS000G013082P07LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G013082P07LogP2 := by
  have hBridge1 : q11EdgeS000G013082P07LogP2 = N3.frac (93937668350497947599849209923053735503122001) (1004258532694242692322814934613489523526350589521) := rfl
  have hBridge2 : q11EdgeS000G013082P07LogP1 = N3.frac (9692144672387940970249) (1002127004273531535453961) := rfl
  have hBridge3 : q11EdgeS000G013082P07LogY = N3.frac (-98448690557) (1001062937219) := rfl
  have hInt4 : (1001062937219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1001062937219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1002127004273531535453961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-98448690557 : Int) * (-98448690557 : Int) * (1002127004273531535453961 : Int) = (9692144672387940970249 : Int) * 1001062937219 * 1001062937219 := rfl
  have hBridge8 : (q11EdgeS000G013082P07LogY * q11EdgeS000G013082P07LogY) = N3.frac (9692144672387940970249) (1002127004273531535453961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G013082P07LogY ^ 2) = (q11EdgeS000G013082P07LogY * q11EdgeS000G013082P07LogY) := pow_two q11EdgeS000G013082P07LogY
  have hBridge10 : (q11EdgeS000G013082P07LogY ^ 2) = N3.frac (9692144672387940970249) (1002127004273531535453961) := hBridge9.trans hBridge8
  have hInt11 : (1002127004273531535453961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1002127004273531535453961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1004258532694242692322814934613489523526350589521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9692144672387940970249 : Int) * (9692144672387940970249 : Int) * (1004258532694242692322814934613489523526350589521 : Int) = (93937668350497947599849209923053735503122001 : Int) * 1002127004273531535453961 * 1002127004273531535453961 := rfl
  have hBridge15 : (q11EdgeS000G013082P07LogP1 * (q11EdgeS000G013082P07LogY ^ 2)) = N3.frac (93937668350497947599849209923053735503122001) (1004258532694242692322814934613489523526350589521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1004258532694242692322814934613489523526350589521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1004258532694242692322814934613489523526350589521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (93937668350497947599849209923053735503122001 : Int) * 1004258532694242692322814934613489523526350589521 = (93937668350497947599849209923053735503122001 : Int) * 1004258532694242692322814934613489523526350589521 := rfl
  have hBridge19 : (q11EdgeS000G013082P07LogP1 * (q11EdgeS000G013082P07LogY ^ 2)) = q11EdgeS000G013082P07LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G013082P07LogY ^ 2) 1 q11EdgeS000G013082P07LogP1 q11EdgeS000G013082P07LogP2 q11EdgeS000G013082P07LogP1_exact hBridge19
theorem q11EdgeS000G013082P07LogP3_exact : (q11EdgeS000G013082P07LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G013082P07LogP3 := by
  have hBridge1 : q11EdgeS000G013082P07LogP3 = N3.frac (910457471839823981579634661153303455829926686142173639236558348249) (1006394594885013855746954428324675545632159042938969132373379684704542681) := rfl
  have hBridge2 : q11EdgeS000G013082P07LogP2 = N3.frac (93937668350497947599849209923053735503122001) (1004258532694242692322814934613489523526350589521) := rfl
  have hBridge3 : q11EdgeS000G013082P07LogY = N3.frac (-98448690557) (1001062937219) := rfl
  have hInt4 : (1001062937219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1001062937219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1002127004273531535453961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-98448690557 : Int) * (-98448690557 : Int) * (1002127004273531535453961 : Int) = (9692144672387940970249 : Int) * 1001062937219 * 1001062937219 := rfl
  have hBridge8 : (q11EdgeS000G013082P07LogY * q11EdgeS000G013082P07LogY) = N3.frac (9692144672387940970249) (1002127004273531535453961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G013082P07LogY ^ 2) = (q11EdgeS000G013082P07LogY * q11EdgeS000G013082P07LogY) := pow_two q11EdgeS000G013082P07LogY
  have hBridge10 : (q11EdgeS000G013082P07LogY ^ 2) = N3.frac (9692144672387940970249) (1002127004273531535453961) := hBridge9.trans hBridge8
  have hInt11 : (1004258532694242692322814934613489523526350589521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1002127004273531535453961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1006394594885013855746954428324675545632159042938969132373379684704542681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (93937668350497947599849209923053735503122001 : Int) * (9692144672387940970249 : Int) * (1006394594885013855746954428324675545632159042938969132373379684704542681 : Int) = (910457471839823981579634661153303455829926686142173639236558348249 : Int) * 1004258532694242692322814934613489523526350589521 * 1002127004273531535453961 := rfl
  have hBridge15 : (q11EdgeS000G013082P07LogP2 * (q11EdgeS000G013082P07LogY ^ 2)) = N3.frac (910457471839823981579634661153303455829926686142173639236558348249) (1006394594885013855746954428324675545632159042938969132373379684704542681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1006394594885013855746954428324675545632159042938969132373379684704542681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1006394594885013855746954428324675545632159042938969132373379684704542681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (910457471839823981579634661153303455829926686142173639236558348249 : Int) * 1006394594885013855746954428324675545632159042938969132373379684704542681 = (910457471839823981579634661153303455829926686142173639236558348249 : Int) * 1006394594885013855746954428324675545632159042938969132373379684704542681 := rfl
  have hBridge19 : (q11EdgeS000G013082P07LogP2 * (q11EdgeS000G013082P07LogY ^ 2)) = q11EdgeS000G013082P07LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G013082P07LogY ^ 2) 2 q11EdgeS000G013082P07LogP2 q11EdgeS000G013082P07LogP3 q11EdgeS000G013082P07LogP2_exact hBridge19
theorem q11EdgeS000G013082P07LogP4_exact : (q11EdgeS000G013082P07LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G013082P07LogP4 := by
  have hBridge1 : q11EdgeS000G013082P07LogP4 = N3.frac (8824285535128143795480875135334897238727974161229670946177991286961927620579217890244001) (1008535200489193318569648508528868635139859987362361535223762082174754086697059120055104235009441) := rfl
  have hBridge2 : q11EdgeS000G013082P07LogP3 = N3.frac (910457471839823981579634661153303455829926686142173639236558348249) (1006394594885013855746954428324675545632159042938969132373379684704542681) := rfl
  have hBridge3 : q11EdgeS000G013082P07LogY = N3.frac (-98448690557) (1001062937219) := rfl
  have hInt4 : (1001062937219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1001062937219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1002127004273531535453961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-98448690557 : Int) * (-98448690557 : Int) * (1002127004273531535453961 : Int) = (9692144672387940970249 : Int) * 1001062937219 * 1001062937219 := rfl
  have hBridge8 : (q11EdgeS000G013082P07LogY * q11EdgeS000G013082P07LogY) = N3.frac (9692144672387940970249) (1002127004273531535453961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G013082P07LogY ^ 2) = (q11EdgeS000G013082P07LogY * q11EdgeS000G013082P07LogY) := pow_two q11EdgeS000G013082P07LogY
  have hBridge10 : (q11EdgeS000G013082P07LogY ^ 2) = N3.frac (9692144672387940970249) (1002127004273531535453961) := hBridge9.trans hBridge8
  have hInt11 : (1006394594885013855746954428324675545632159042938969132373379684704542681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1002127004273531535453961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1008535200489193318569648508528868635139859987362361535223762082174754086697059120055104235009441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (910457471839823981579634661153303455829926686142173639236558348249 : Int) * (9692144672387940970249 : Int) * (1008535200489193318569648508528868635139859987362361535223762082174754086697059120055104235009441 : Int) = (8824285535128143795480875135334897238727974161229670946177991286961927620579217890244001 : Int) * 1006394594885013855746954428324675545632159042938969132373379684704542681 * 1002127004273531535453961 := rfl
  have hBridge15 : (q11EdgeS000G013082P07LogP3 * (q11EdgeS000G013082P07LogY ^ 2)) = N3.frac (8824285535128143795480875135334897238727974161229670946177991286961927620579217890244001) (1008535200489193318569648508528868635139859987362361535223762082174754086697059120055104235009441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1008535200489193318569648508528868635139859987362361535223762082174754086697059120055104235009441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1008535200489193318569648508528868635139859987362361535223762082174754086697059120055104235009441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8824285535128143795480875135334897238727974161229670946177991286961927620579217890244001 : Int) * 1008535200489193318569648508528868635139859987362361535223762082174754086697059120055104235009441 = (8824285535128143795480875135334897238727974161229670946177991286961927620579217890244001 : Int) * 1008535200489193318569648508528868635139859987362361535223762082174754086697059120055104235009441 := rfl
  have hBridge19 : (q11EdgeS000G013082P07LogP3 * (q11EdgeS000G013082P07LogY ^ 2)) = q11EdgeS000G013082P07LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G013082P07LogY ^ 2) 3 q11EdgeS000G013082P07LogP3 q11EdgeS000G013082P07LogP4 q11EdgeS000G013082P07LogP3_exact hBridge19
theorem q11EdgeS000G013082P07LogP5_exact : (q11EdgeS000G013082P07LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G013082P07LogP5 := by
  have hBridge1 : q11EdgeS000G013082P07LogP5 = N3.frac (85526252036922209616871649897398643329530286042456665503997857521377765652760382613506288799819508539291726249) (1010680359170640816664196872674478221881835246278355804163662496696305333042250993759601122983228622231232309851055845801) := rfl
  have hBridge2 : q11EdgeS000G013082P07LogP4 = N3.frac (8824285535128143795480875135334897238727974161229670946177991286961927620579217890244001) (1008535200489193318569648508528868635139859987362361535223762082174754086697059120055104235009441) := rfl
  have hBridge3 : q11EdgeS000G013082P07LogY = N3.frac (-98448690557) (1001062937219) := rfl
  have hInt4 : (1001062937219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1001062937219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1002127004273531535453961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-98448690557 : Int) * (-98448690557 : Int) * (1002127004273531535453961 : Int) = (9692144672387940970249 : Int) * 1001062937219 * 1001062937219 := rfl
  have hBridge8 : (q11EdgeS000G013082P07LogY * q11EdgeS000G013082P07LogY) = N3.frac (9692144672387940970249) (1002127004273531535453961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G013082P07LogY ^ 2) = (q11EdgeS000G013082P07LogY * q11EdgeS000G013082P07LogY) := pow_two q11EdgeS000G013082P07LogY
  have hBridge10 : (q11EdgeS000G013082P07LogY ^ 2) = N3.frac (9692144672387940970249) (1002127004273531535453961) := hBridge9.trans hBridge8
  have hInt11 : (1008535200489193318569648508528868635139859987362361535223762082174754086697059120055104235009441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1002127004273531535453961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1010680359170640816664196872674478221881835246278355804163662496696305333042250993759601122983228622231232309851055845801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8824285535128143795480875135334897238727974161229670946177991286961927620579217890244001 : Int) * (9692144672387940970249 : Int) * (1010680359170640816664196872674478221881835246278355804163662496696305333042250993759601122983228622231232309851055845801 : Int) = (85526252036922209616871649897398643329530286042456665503997857521377765652760382613506288799819508539291726249 : Int) * 1008535200489193318569648508528868635139859987362361535223762082174754086697059120055104235009441 * 1002127004273531535453961 := rfl
  have hBridge15 : (q11EdgeS000G013082P07LogP4 * (q11EdgeS000G013082P07LogY ^ 2)) = N3.frac (85526252036922209616871649897398643329530286042456665503997857521377765652760382613506288799819508539291726249) (1010680359170640816664196872674478221881835246278355804163662496696305333042250993759601122983228622231232309851055845801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1010680359170640816664196872674478221881835246278355804163662496696305333042250993759601122983228622231232309851055845801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1010680359170640816664196872674478221881835246278355804163662496696305333042250993759601122983228622231232309851055845801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (85526252036922209616871649897398643329530286042456665503997857521377765652760382613506288799819508539291726249 : Int) * 1010680359170640816664196872674478221881835246278355804163662496696305333042250993759601122983228622231232309851055845801 = (85526252036922209616871649897398643329530286042456665503997857521377765652760382613506288799819508539291726249 : Int) * 1010680359170640816664196872674478221881835246278355804163662496696305333042250993759601122983228622231232309851055845801 := rfl
  have hBridge19 : (q11EdgeS000G013082P07LogP4 * (q11EdgeS000G013082P07LogY ^ 2)) = q11EdgeS000G013082P07LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G013082P07LogY ^ 2) 4 q11EdgeS000G013082P07LogP4 q11EdgeS000G013082P07LogP5 q11EdgeS000G013082P07LogP4_exact hBridge19
theorem q11EdgeS000G013082P07LogP6_exact : (q11EdgeS000G013082P07LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G013082P07LogP6 := by
  have hBridge1 : q11EdgeS000G013082P07LogP6 = N3.frac (828932808028963878413593837431427754027633573123426607356200170698394814905926697106764021885856024299619989096739068348295161366001) (1012830080613771156860911062124718953656235857246118643687863334106243034428066411030816369081750860979061219584471828221109487688965997350667761) := rfl
  have hBridge2 : q11EdgeS000G013082P07LogP5 = N3.frac (85526252036922209616871649897398643329530286042456665503997857521377765652760382613506288799819508539291726249) (1010680359170640816664196872674478221881835246278355804163662496696305333042250993759601122983228622231232309851055845801) := rfl
  have hBridge3 : q11EdgeS000G013082P07LogY = N3.frac (-98448690557) (1001062937219) := rfl
  have hInt4 : (1001062937219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1001062937219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1002127004273531535453961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-98448690557 : Int) * (-98448690557 : Int) * (1002127004273531535453961 : Int) = (9692144672387940970249 : Int) * 1001062937219 * 1001062937219 := rfl
  have hBridge8 : (q11EdgeS000G013082P07LogY * q11EdgeS000G013082P07LogY) = N3.frac (9692144672387940970249) (1002127004273531535453961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G013082P07LogY ^ 2) = (q11EdgeS000G013082P07LogY * q11EdgeS000G013082P07LogY) := pow_two q11EdgeS000G013082P07LogY
  have hBridge10 : (q11EdgeS000G013082P07LogY ^ 2) = N3.frac (9692144672387940970249) (1002127004273531535453961) := hBridge9.trans hBridge8
  have hInt11 : (1010680359170640816664196872674478221881835246278355804163662496696305333042250993759601122983228622231232309851055845801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1002127004273531535453961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1012830080613771156860911062124718953656235857246118643687863334106243034428066411030816369081750860979061219584471828221109487688965997350667761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (85526252036922209616871649897398643329530286042456665503997857521377765652760382613506288799819508539291726249 : Int) * (9692144672387940970249 : Int) * (1012830080613771156860911062124718953656235857246118643687863334106243034428066411030816369081750860979061219584471828221109487688965997350667761 : Int) = (828932808028963878413593837431427754027633573123426607356200170698394814905926697106764021885856024299619989096739068348295161366001 : Int) * 1010680359170640816664196872674478221881835246278355804163662496696305333042250993759601122983228622231232309851055845801 * 1002127004273531535453961 := rfl
  have hBridge15 : (q11EdgeS000G013082P07LogP5 * (q11EdgeS000G013082P07LogY ^ 2)) = N3.frac (828932808028963878413593837431427754027633573123426607356200170698394814905926697106764021885856024299619989096739068348295161366001) (1012830080613771156860911062124718953656235857246118643687863334106243034428066411030816369081750860979061219584471828221109487688965997350667761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1012830080613771156860911062124718953656235857246118643687863334106243034428066411030816369081750860979061219584471828221109487688965997350667761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1012830080613771156860911062124718953656235857246118643687863334106243034428066411030816369081750860979061219584471828221109487688965997350667761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (828932808028963878413593837431427754027633573123426607356200170698394814905926697106764021885856024299619989096739068348295161366001 : Int) * 1012830080613771156860911062124718953656235857246118643687863334106243034428066411030816369081750860979061219584471828221109487688965997350667761 = (828932808028963878413593837431427754027633573123426607356200170698394814905926697106764021885856024299619989096739068348295161366001 : Int) * 1012830080613771156860911062124718953656235857246118643687863334106243034428066411030816369081750860979061219584471828221109487688965997350667761 := rfl
  have hBridge19 : (q11EdgeS000G013082P07LogP5 * (q11EdgeS000G013082P07LogY ^ 2)) = q11EdgeS000G013082P07LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G013082P07LogY ^ 2) 5 q11EdgeS000G013082P07LogP5 q11EdgeS000G013082P07LogP6 q11EdgeS000G013082P07LogP5_exact hBridge19
def q11EdgeS000G013082P07LogPositive : QI := ⟨((272580513903 : Rat) / 549755813888), ((17036282119 : Rat) / 34359738368)⟩
theorem q11EdgeS000G013082P07LogPositive_exact : logPos q11EdgeS000G013082P07LogArgument q11EdgeS000G013082P07LogK = q11EdgeS000G013082P07LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G013082P07LogArgument q11EdgeS000G013082P07LogK q11EdgeS000G013082P07LogDown q11EdgeS000G013082P07LogUp q11EdgeS000G013082P07LogY q11EdgeS000G013082P07LogH0 q11EdgeS000G013082P07LogP6 q11EdgeS000G013082P07LogPositive
    q11EdgeS000G013082P07LogDown_exact q11EdgeS000G013082P07LogUp_exact q11EdgeS000G013082P07LogY_exact q11EdgeS000G013082P07LogH0_exact q11EdgeS000G013082P07LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G013082P07LogDown = N3.frac (451307123331) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G013082P07LogUp = N3.frac (902614246663) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G013082P07LogY = N3.frac (-98448690557) (1001062937219) := rfl
  have hBridge7 : q11EdgeS000G013082P07LogH0 = N3.frac (501909055630620368658996658467954910455930431900280946341887017501774243740585507794966120131160332263519677598379431984724) (500286777789467204248777451973866719831508446907786123061012935864671139855914241911002555876698168004459993376272643671495) := rfl
  have hBridge8 : q11EdgeS000G013082P07LogP6 = N3.frac (828932808028963878413593837431427754027633573123426607356200170698394814905926697106764021885856024299619989096739068348295161366001) (1012830080613771156860911062124718953656235857246118643687863334106243034428066411030816369081750860979061219584471828221109487688965997350667761) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (451307123331 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 451307123330 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G013082P07LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1001062937219 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1001062937218 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-98448690557 : Int) * 1 < (0 : Int) * 1001062937219 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 98448690556 rfl
  have hBridge16 : q11EdgeS000G013082P07LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G013082P07LogY) = N3.frac (98448690557) (1001062937219) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-98448690557) (1001062937219))
  have hInt18 : (1001062937219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (500286777789467204248777451973866719831508446907786123061012935864671139855914241911002555876698168004459993376272643671495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (500818551225753211486353352462817727783362802644917294392106200722042158757662247456001930178943637662061048861228777335944956844872405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-98448690557 : Int) * (501909055630620368658996658467954910455930431900280946341887017501774243740585507794966120131160332263519677598379431984724 : Int) * (500818551225753211486353352462817727783362802644917294392106200722042158757662247456001930178943637662061048861228777335944956844872405 : Int) = (-49412289305535043168050823083608706680104538875670120367775556113487815720489596838905330963091491804364552119563261624137521427051268 : Int) * 1001062937219 * 500286777789467204248777451973866719831508446907786123061012935864671139855914241911002555876698168004459993376272643671495 := rfl
  have hBridge22 : (q11EdgeS000G013082P07LogY * q11EdgeS000G013082P07LogH0) = N3.frac (-49412289305535043168050823083608706680104538875670120367775556113487815720489596838905330963091491804364552119563261624137521427051268) (500818551225753211486353352462817727783362802644917294392106200722042158757662247456001930178943637662061048861228777335944956844872405) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (500818551225753211486353352462817727783362802644917294392106200722042158757662247456001930178943637662061048861228777335944956844872405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (500818551225753211486353352462817727783362802644917294392106200722042158757662247456001930178943637662061048861228777335944956844872405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-49412289305535043168050823083608706680104538875670120367775556113487815720489596838905330963091491804364552119563261624137521427051268 : Int) * (500818551225753211486353352462817727783362802644917294392106200722042158757662247456001930178943637662061048861228777335944956844872405 : Int) = (-98824578611070086336101646167217413360209077751340240735551112226975631440979193677810661926182983608729104239126523248275042854102536 : Int) * 1 * 500818551225753211486353352462817727783362802644917294392106200722042158757662247456001930178943637662061048861228777335944956844872405 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G013082P07LogY * q11EdgeS000G013082P07LogH0)) = N3.frac (-98824578611070086336101646167217413360209077751340240735551112226975631440979193677810661926182983608729104239126523248275042854102536) (500818551225753211486353352462817727783362802644917294392106200722042158757662247456001930178943637662061048861228777335944956844872405) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1001062937219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1012830080613771156860911062124718953656235857246118643687863334106243034428066411030816369081750860979061219584471828221109487688965997350667761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1013906655402978304587487211698900138651991806470227914037528963462649992249619501197304775956402294822881158534447695041782679524904621604877241157670296659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (98448690557 : Int) * (828932808028963878413593837431427754027633573123426607356200170698394814905926697106764021885856024299619989096739068348295161366001 : Int) * (1013906655402978304587487211698900138651991806470227914037528963462649992249619501197304775956402294822881158534447695041782679524904621604877241157670296659 : Int) = (81607349510188549959270471763568794662968008067412458035110890480436849709286868468788878382261415311327560959276578477593783439821813869552557 : Int) * 1001062937219 * 1012830080613771156860911062124718953656235857246118643687863334106243034428066411030816369081750860979061219584471828221109487688965997350667761 := rfl
  have hBridge32 : ((-q11EdgeS000G013082P07LogY) * q11EdgeS000G013082P07LogP6) = N3.frac (81607349510188549959270471763568794662968008067412458035110890480436849709286868468788878382261415311327560959276578477593783439821813869552557) (1013906655402978304587487211698900138651991806470227914037528963462649992249619501197304775956402294822881158534447695041782679524904621604877241157670296659) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1001062937219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1001062937219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (1002127004273531535453961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-98448690557 : Int) * (-98448690557 : Int) * (1002127004273531535453961 : Int) = (9692144672387940970249 : Int) * 1001062937219 * 1001062937219 := rfl
  have hBridge37 : (q11EdgeS000G013082P07LogY * q11EdgeS000G013082P07LogY) = N3.frac (9692144672387940970249) (1002127004273531535453961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G013082P07LogY ^ 2) = (q11EdgeS000G013082P07LogY * q11EdgeS000G013082P07LogY) := pow_two q11EdgeS000G013082P07LogY
  have hBridge39 : (q11EdgeS000G013082P07LogY ^ 2) = N3.frac (9692144672387940970249) (1002127004273531535453961) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1002127004273531535453961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1002127004273531535453961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 1002127004273531535453961 - (9692144672387940970249 : Int) * 1) * (1002127004273531535453961 : Int) = (992434859601143594483712 : Int) * 1 * 1002127004273531535453961 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G013082P07LogY ^ 2)) = N3.frac (992434859601143594483712) (1002127004273531535453961) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (1013906655402978304587487211698900138651991806470227914037528963462649992249619501197304775956402294822881158534447695041782679524904621604877241157670296659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1002127004273531535453961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1004100582972481878137839603507219975966294946791620564557809463036789109202918061863394948387217074812605037968299017015718136179435194375337373693879779328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (992434859601143594483712 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (81607349510188549959270471763568794662968008067412458035110890480436849709286868468788878382261415311327560959276578477593783439821813869552557 : Int) * 1002127004273531535453961 * (1004100582972481878137839603507219975966294946791620564557809463036789109202918061863394948387217074812605037968299017015718136179435194375337373693879779328 : Int) = (81607349510188549959270471763568794662968008067412458035110890480436849709286868468788878382261415311327560959276578477593783439821813869552557 : Int) * 1013906655402978304587487211698900138651991806470227914037528963462649992249619501197304775956402294822881158534447695041782679524904621604877241157670296659 * (992434859601143594483712 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G013082P07LogY) * q11EdgeS000G013082P07LogP6) / ((1 : Rat) - (q11EdgeS000G013082P07LogY ^ 2))) = N3.frac (81607349510188549959270471763568794662968008067412458035110890480436849709286868468788878382261415311327560959276578477593783439821813869552557) (1004100582972481878137839603507219975966294946791620564557809463036789109202918061863394948387217074812605037968299017015718136179435194375337373693879779328) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (1004100582972481878137839603507219975966294946791620564557809463036789109202918061863394948387217074812605037968299017015718136179435194375337373693879779328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (502050291486240939068919801753609987983147473395810282278904731518394554601459030931697474193608537406302518984149508507859068089717597187668686846939889664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (81607349510188549959270471763568794662968008067412458035110890480436849709286868468788878382261415311327560959276578477593783439821813869552557 : Int) * (502050291486240939068919801753609987983147473395810282278904731518394554601459030931697474193608537406302518984149508507859068089717597187668686846939889664 : Int) = (81607349510188549959270471763568794662968008067412458035110890480436849709286868468788878382261415311327560959276578477593783439821813869552557 : Int) * 1 * 1004100582972481878137839603507219975966294946791620564557809463036789109202918061863394948387217074812605037968299017015718136179435194375337373693879779328 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G013082P07LogY) * q11EdgeS000G013082P07LogP6) / ((1 : Rat) - (q11EdgeS000G013082P07LogY ^ 2)))) = N3.frac (81607349510188549959270471763568794662968008067412458035110890480436849709286868468788878382261415311327560959276578477593783439821813869552557) (502050291486240939068919801753609987983147473395810282278904731518394554601459030931697474193608537406302518984149508507859068089717597187668686846939889664) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS000G013082P07LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS000G013082P07LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS000G013082P07LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G013082P07LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((902614246663 : Int) * 549755813888 - (451307123331 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS000G013082P07LogUp - q11EdgeS000G013082P07LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (902614246662 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (451307123331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (902614246662 : Int) = (1 : Int) * 1099511627776 * (451307123331 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G013082P07LogUp - q11EdgeS000G013082P07LogDown) / q11EdgeS000G013082P07LogDown) = N3.frac (1) (902614246662) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (500818551225753211486353352462817727783362802644917294392106200722042158757662247456001930178943637662061048861228777335944956844872405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (502050291486240939068919801753609987983147473395810282278904731518394554601459030931697474193608537406302518984149508507859068089717597187668686846939889664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (82838298095229754946371767289345648017219333110308696576019280700535101509240740103730083241945408672039915632384668903796746234803403535965333329745081794560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-98824578611070086336101646167217413360209077751340240735551112226975631440979193677810661926182983608729104239126523248275042854102536 : Int) * 502050291486240939068919801753609987983147473395810282278904731518394554601459030931697474193608537406302518984149508507859068089717597187668686846939889664 - (81607349510188549959270471763568794662968008067412458035110890480436849709286868468788878382261415311327560959276578477593783439821813869552557 : Int) * 500818551225753211486353352462817727783362802644917294392106200722042158757662247456001930178943637662061048861228777335944956844872405) * (82838298095229754946371767289345648017219333110308696576019280700535101509240740103730083241945408672039915632384668903796746234803403535965333329745081794560 : Int) = (-16346159466516718442949797490530391824269257618827416374259837788929531044772693302194729616578714304938761817624062421744412339455334684599446876721481154177 : Int) * 500818551225753211486353352462817727783362802644917294392106200722042158757662247456001930178943637662061048861228777335944956844872405 * 502050291486240939068919801753609987983147473395810282278904731518394554601459030931697474193608537406302518984149508507859068089717597187668686846939889664 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G013082P07LogY * q11EdgeS000G013082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS000G013082P07LogY) * q11EdgeS000G013082P07LogP6) / ((1 : Rat) - (q11EdgeS000G013082P07LogY ^ 2))))) = N3.frac (-16346159466516718442949797490530391824269257618827416374259837788929531044772693302194729616578714304938761817624062421744412339455334684599446876721481154177) (82838298095229754946371767289345648017219333110308696576019280700535101509240740103730083241945408672039915632384668903796746234803403535965333329745081794560) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G013082P07LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (82838298095229754946371767289345648017219333110308696576019280700535101509240740103730083241945408672039915632384668903796746234803403535965333329745081794560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (7900075730822539801251579979834141542169507323294515283204963750890264655040811548588760685152569644168845713842837229137110351066913941952260334944256000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-16346159466516718442949797490530391824269257618827416374259837788929531044772693302194729616578714304938761817624062421744412339455334684599446876721481154177 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 82838298095229754946371767289345648017219333110308696576019280700535101509240740103730083241945408672039915632384668903796746234803403535965333329745081794560) * (7900075730822539801251579979834141542169507323294515283204963750890264655040811548588760685152569644168845713842837229137110351066913941952260334944256000000000000000000000 : Int) = (3917023973519904528496737585339261400269001275494378815583207926837910046710030896556853767954466396979860199192923845244045473220618210533311274114814078302503209685218127 : Int) * 82838298095229754946371767289345648017219333110308696576019280700535101509240740103730083241945408672039915632384668903796746234803403535965333329745081794560 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G013082P07LogY * q11EdgeS000G013082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS000G013082P07LogY) * q11EdgeS000G013082P07LogP6) / ((1 : Rat) - (q11EdgeS000G013082P07LogY ^ 2))))) + ((q11EdgeS000G013082P07LogK : Rat) * L2.lo)) = N3.frac (3917023973519904528496737585339261400269001275494378815583207926837910046710030896556853767954466396979860199192923845244045473220618210533311274114814078302503209685218127) (7900075730822539801251579979834141542169507323294515283204963750890264655040811548588760685152569644168845713842837229137110351066913941952260334944256000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (500818551225753211486353352462817727783362802644917294392106200722042158757662247456001930178943637662061048861228777335944956844872405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (502050291486240939068919801753609987983147473395810282278904731518394554601459030931697474193608537406302518984149508507859068089717597187668686846939889664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (82838298095229754946371767289345648017219333110308696576019280700535101509240740103730083241945408672039915632384668903796746234803403535965333329745081794560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-98824578611070086336101646167217413360209077751340240735551112226975631440979193677810661926182983608729104239126523248275042854102536 : Int) * 502050291486240939068919801753609987983147473395810282278904731518394554601459030931697474193608537406302518984149508507859068089717597187668686846939889664 + (81607349510188549959270471763568794662968008067412458035110890480436849709286868468788878382261415311327560959276578477593783439821813869552557 : Int) * 500818551225753211486353352462817727783362802644917294392106200722042158757662247456001930178943637662061048861228777335944956844872405) * (82838298095229754946371767289345648017219333110308696576019280700535101509240740103730083241945408672039915632384668903796746234803403535965333329745081794560 : Int) = (-16346159466489788017611435269043832568587279916588636931597591677777944450914149141790664949984013975072615550571324326627851068557728736064305678144528810367 : Int) * 500818551225753211486353352462817727783362802644917294392106200722042158757662247456001930178943637662061048861228777335944956844872405 * 502050291486240939068919801753609987983147473395810282278904731518394554601459030931697474193608537406302518984149508507859068089717597187668686846939889664 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G013082P07LogY * q11EdgeS000G013082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS000G013082P07LogY) * q11EdgeS000G013082P07LogP6) / ((1 : Rat) - (q11EdgeS000G013082P07LogY ^ 2))))) = N3.frac (-16346159466489788017611435269043832568587279916588636931597591677777944450914149141790664949984013975072615550571324326627851068557728736064305678144528810367) (82838298095229754946371767289345648017219333110308696576019280700535101509240740103730083241945408672039915632384668903796746234803403535965333329745081794560) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (82838298095229754946371767289345648017219333110308696576019280700535101509240740103730083241945408672039915632384668903796746234803403535965333329745081794560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (902614246662 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (82838298095229754946371767289345648017219333110308696576019280700535101509240740103730083241945408672039915632384668903796746234803403535965333329745081794560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-16346159466489788017611435269043832568587279916588636931597591677777944450914149141790664949984013975072615550571324326627851068557728736064305678144528810367 : Int) * 902614246662 + (1 : Int) * 82838298095229754946371767289345648017219333110308696576019280700535101509240740103730083241945408672039915632384668903796746234803403535965333329745081794560) * (82838298095229754946371767289345648017219333110308696576019280700535101509240740103730083241945408672039915632384668903796746234803403535965333329745081794560 : Int) = (-16346159466398012047531660943441662576091162020190191115693044602362951370053989881707575911381885442207274180903662412822435147873698886681698389621099823487 : Int) * 82838298095229754946371767289345648017219333110308696576019280700535101509240740103730083241945408672039915632384668903796746234803403535965333329745081794560 * 902614246662 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G013082P07LogY * q11EdgeS000G013082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS000G013082P07LogY) * q11EdgeS000G013082P07LogP6) / ((1 : Rat) - (q11EdgeS000G013082P07LogY ^ 2))))) + ((q11EdgeS000G013082P07LogUp - q11EdgeS000G013082P07LogDown) / q11EdgeS000G013082P07LogDown)) = N3.frac (-16346159466398012047531660943441662576091162020190191115693044602362951370053989881707575911381885442207274180903662412822435147873698886681698389621099823487) (82838298095229754946371767289345648017219333110308696576019280700535101509240740103730083241945408672039915632384668903796746234803403535965333329745081794560) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G013082P07LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (82838298095229754946371767289345648017219333110308696576019280700535101509240740103730083241945408672039915632384668903796746234803403535965333329745081794560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (7900075730822539801251579979834141542169507323294515283204963750890264655040811548588760685152569644168845713842837229137110351066913941952260334944256000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-16346159466398012047531660943441662576091162020190191115693044602362951370053989881707575911381885442207274180903662412822435147873698886681698389621099823487 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 82838298095229754946371767289345648017219333110308696576019280700535101509240740103730083241945408672039915632384668903796746234803403535965333329745081794560) * (7900075730822539801251579979834141542169507323294515283204963750890264655040811548588760685152569644168845713842837229137110351066913941952260334944256000000000000000000000 : Int) = (3917023973531225252554981798937890303002276437802744723880175673541714861172189357287186028725842968905521068787721496305486618851838118944484640025838623421404017383443633 : Int) * 82838298095229754946371767289345648017219333110308696576019280700535101509240740103730083241945408672039915632384668903796746234803403535965333329745081794560 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G013082P07LogY * q11EdgeS000G013082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS000G013082P07LogY) * q11EdgeS000G013082P07LogP6) / ((1 : Rat) - (q11EdgeS000G013082P07LogY ^ 2))))) + ((q11EdgeS000G013082P07LogUp - q11EdgeS000G013082P07LogDown) / q11EdgeS000G013082P07LogDown)) + ((q11EdgeS000G013082P07LogK : Rat) * L2.hi)) = N3.frac (3917023973531225252554981798937890303002276437802744723880175673541714861172189357287186028725842968905521068787721496305486618851838118944484640025838623421404017383443633) (7900075730822539801251579979834141542169507323294515283204963750890264655040811548588760685152569644168845713842837229137110351066913941952260334944256000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (7900075730822539801251579979834141542169507323294515283204963750890264655040811548588760685152569644168845713842837229137110351066913941952260334944256000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (545161027806 : Int) * 7900075730822539801251579979834141542169507323294515283204963750890264655040811548588760685152569644168845713842837229137110351066913941952260334944256000000000000000000000 ≤ (3917023973519904528496737585339261400269001275494378815583207926837910046710030896556853767954466396979860199192923845244045473220618210533311274114814078302503209685218127 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2033356621907413774097658872524173252762792825270654213107165102607401835475676195274702855736273940328392757537344747685852553264081690175342074004091016458831383391895552 rfl
  have hInt115 : (3917023973519904528496737585339261400269001275494378815583207926837910046710030896556853767954466396979860199192923845244045473220618210533311274114814078302503209685218127 : Int) * 1099511627776 < ((545161027806 : Int)+1) * 7900075730822539801251579979834141542169507323294515283204963750890264655040811548588760685152569644168845713842837229137110351066913941952260334944256000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5866719108915126027153921107309968289406714498023861070097798648282862819565135353314057829416295703840452956305492481451257797802832251776918260940164983541168616608104447 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G013082P07LogY * q11EdgeS000G013082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS000G013082P07LogY) * q11EdgeS000G013082P07LogP6) / ((1 : Rat) - (q11EdgeS000G013082P07LogY ^ 2))))) + ((q11EdgeS000G013082P07LogK : Rat) * L2.lo))) = N3.frac (545161027806) 1099511627776 := root129_rdn_cert (545161027806 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (7900075730822539801251579979834141542169507323294515283204963750890264655040811548588760685152569644168845713842837229137110351066913941952260334944256000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((545161027808 : Int)-1) * 7900075730822539801251579979834141542169507323294515283204963750890264655040811548588760685152569644168845713842837229137110351066913941952260334944256000000000000000000000 < (3917023973531225252554981798937890303002276437802744723880175673541714861172189357287186028725842968905521068787721496305486618851838118944484640025838623421404017383443633 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6580548627967893899207578458714180979975286996199890113173491433590652292493062464748306156837829888883177903600915739953614703984029207190548526632417552615909272173150207 rfl
  have hInt119 : (3917023973531225252554981798937890303002276437802744723880175673541714861172189357287186028725842968905521068787721496305486618851838118944484640025838623421404017383443633 : Int) * 1099511627776 ≤ (545161027808 : Int) * 7900075730822539801251579979834141542169507323294515283204963750890264655040811548588760685152569644168845713842837229137110351066913941952260334944256000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1319527102854645902044001521119960562194220327094625170031472317299612362547749083840454528314739755285667810241921489183495647082884734761711808311838447384090727826849792 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G013082P07LogY * q11EdgeS000G013082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS000G013082P07LogY) * q11EdgeS000G013082P07LogP6) / ((1 : Rat) - (q11EdgeS000G013082P07LogY ^ 2))))) + ((q11EdgeS000G013082P07LogUp - q11EdgeS000G013082P07LogDown) / q11EdgeS000G013082P07LogDown)) + ((q11EdgeS000G013082P07LogK : Rat) * L2.hi))) = N3.frac (545161027808) 1099511627776 := root129_rup_cert (545161027808 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G013082P07LogPositive.lo = N3.frac (272580513903) (549755813888) := rfl
  have hBridge122 : q11EdgeS000G013082P07LogPositive.hi = N3.frac (17036282119) (34359738368) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (545161027806 : Int) * 549755813888 = (272580513903 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G013082P07LogY * q11EdgeS000G013082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS000G013082P07LogY) * q11EdgeS000G013082P07LogP6) / ((1 : Rat) - (q11EdgeS000G013082P07LogY ^ 2))))) + ((q11EdgeS000G013082P07LogK : Rat) * L2.lo))) = q11EdgeS000G013082P07LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (545161027808 : Int) * 34359738368 = (17036282119 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G013082P07LogY * q11EdgeS000G013082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS000G013082P07LogY) * q11EdgeS000G013082P07LogP6) / ((1 : Rat) - (q11EdgeS000G013082P07LogY ^ 2))))) + ((q11EdgeS000G013082P07LogUp - q11EdgeS000G013082P07LogDown) / q11EdgeS000G013082P07LogDown)) + ((q11EdgeS000G013082P07LogK : Rat) * L2.hi))) = q11EdgeS000G013082P07LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G013082P07LogValue : QI := ⟨((272580513903 : Rat) / 549755813888), ((17036282119 : Rat) / 34359738368)⟩
theorem q11EdgeS000G013082P07LogValue_exact : logI q11EdgeS000G013082P07LogArgument = q11EdgeS000G013082P07LogValue := by
  refine q11LogI082_exact q11EdgeS000G013082P07LogArgument q11EdgeS000G013082P07LogK q11EdgeS000G013082P07LogPositive q11EdgeS000G013082P07LogValue q11EdgeS000G013082P07LogK_exact q11EdgeS000G013082P07LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G013082P07LogArgument = N3.frac (4009272091186456298905935335979046249) (2441929816350588237994000846312890625) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2441929816350588237994000846312890625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2441929816350588237994000846312890624 rfl
  have hInt7 : (0 : Int) * 2441929816350588237994000846312890625 < (4009272091186456298905935335979046249 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4009272091186456298905935335979046248 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G013082P07LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G013082P07LogPositive.lo = N3.frac (272580513903) (549755813888) := rfl
  have hBridge10 : q11EdgeS000G013082P07LogPositive.hi = N3.frac (17036282119) (34359738368) := rfl
  have hBridge11 : q11EdgeS000G013082P07LogValue.lo = N3.frac (272580513903) (549755813888) := rfl
  have hBridge12 : q11EdgeS000G013082P07LogValue.hi = N3.frac (17036282119) (34359738368) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (272580513903 : Int) * 549755813888 = (272580513903 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS000G013082P07LogPositive.lo = q11EdgeS000G013082P07LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (17036282119 : Int) * 34359738368 = (17036282119 : Int) * 34359738368 := rfl
  have hBridge20 : q11EdgeS000G013082P07LogPositive.hi = q11EdgeS000G013082P07LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G013082P07AtanMagnitude : Rat := ((2001973862873868307 : Rat) / 37050554062500000)
def q11EdgeS000G013082P07AtanReduced : Rat := ((37050554062500000 : Rat) / 2001973862873868307)
def q11EdgeS000G013082P07AtanRatio : Rat := ((37050554062500000 : Rat) / 2001973862873868307)
def q11EdgeS000G013082P07AtanDown : Rat := ((5087168689 : Rat) / 274877906944)
def q11EdgeS000G013082P07AtanUp : Rat := ((20348674757 : Rat) / 1099511627776)
def q11EdgeS000G013082P07AtanIndex : Nat := 0
theorem q11EdgeS000G013082P07AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G013082P07AtanArgument = q11EdgeS000G013082P07AtanMagnitude := by
  have hBridge1 : q11EdgeS000G013082P07AtanArgument = N3.frac (2001973862873868307) (37050554062500000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (37050554062500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 37050554062499999 rfl
  have hInt5 : (0 : Int) * 37050554062500000 ≤ (2001973862873868307 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2001973862873868307 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G013082P07AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G013082P07AtanMagnitude = N3.frac (2001973862873868307) (37050554062500000) := rfl
  have hInt8 : (37050554062500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (37050554062500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2001973862873868307 : Int) * 37050554062500000 = (2001973862873868307 : Int) * 37050554062500000 := rfl
  have hBridge11 : q11EdgeS000G013082P07AtanArgument = q11EdgeS000G013082P07AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G013082P07AtanReduced_exact : q11AtanPArg082 q11EdgeS000G013082P07AtanMagnitude = q11EdgeS000G013082P07AtanReduced := by
  have hBridge1 : q11EdgeS000G013082P07AtanMagnitude = N3.frac (2001973862873868307) (37050554062500000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (37050554062500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 37050554062499999 rfl
  have hInt5 : (1 : Int) * 37050554062500000 < (2001973862873868307 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1964923308811368306 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G013082P07AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (37050554062500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2001973862873868307 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2001973862873868307 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 37050554062500000 * (2001973862873868307 : Int) = (37050554062500000 : Int) * 1 * (2001973862873868307 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G013082P07AtanMagnitude) = N3.frac (37050554062500000) (2001973862873868307) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G013082P07AtanReduced = N3.frac (37050554062500000) (2001973862873868307) := rfl
  have hInt14 : (2001973862873868307 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2001973862873868307 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (37050554062500000 : Int) * 2001973862873868307 = (37050554062500000 : Int) * 2001973862873868307 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G013082P07AtanMagnitude) = q11EdgeS000G013082P07AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G013082P07AtanIndex_exact : atIdx q11EdgeS000G013082P07AtanReduced = q11EdgeS000G013082P07AtanIndex := by
  have hBridge1 : q11EdgeS000G013082P07AtanReduced = N3.frac (37050554062500000) (2001973862873868307) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (2001973862873868307 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2001973862873868306 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (37050554062500000 : Int) * 8 < (1 : Int) * 2001973862873868307 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1705569430373868306 rfl
  have hBridge13 : q11EdgeS000G013082P07AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G013082P07AtanIndex]
theorem q11EdgeS000G013082P07AtanRatio_exact : (q11EdgeS000G013082P07AtanReduced - (q11EdgeS000G013082P07AtanIndex : Rat) / 4) / (1 + q11EdgeS000G013082P07AtanReduced * ((q11EdgeS000G013082P07AtanIndex : Rat) / 4)) = q11EdgeS000G013082P07AtanRatio := by
  have hBridge1 : q11EdgeS000G013082P07AtanReduced = N3.frac (37050554062500000) (2001973862873868307) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G013082P07AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G013082P07AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G013082P07AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G013082P07AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (2001973862873868307 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2001973862873868307 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((37050554062500000 : Int) * 1 - (0 : Int) * 2001973862873868307) * (2001973862873868307 : Int) = (37050554062500000 : Int) * 2001973862873868307 * 1 := rfl
  have hBridge16 : (q11EdgeS000G013082P07AtanReduced - ((q11EdgeS000G013082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (37050554062500000) (2001973862873868307) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (2001973862873868307 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (37050554062500000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 2001973862873868307 * 1 := rfl
  have hBridge22 : (q11EdgeS000G013082P07AtanReduced * ((q11EdgeS000G013082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G013082P07AtanReduced * ((q11EdgeS000G013082P07AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2001973862873868307 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2001973862873868307 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (37050554062500000 : Int) * 1 * (2001973862873868307 : Int) = (37050554062500000 : Int) * 2001973862873868307 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G013082P07AtanReduced - ((q11EdgeS000G013082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G013082P07AtanReduced * ((q11EdgeS000G013082P07AtanIndex : Rat) / (4 : Rat))))) = N3.frac (37050554062500000) (2001973862873868307) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G013082P07AtanRatio = N3.frac (37050554062500000) (2001973862873868307) := rfl
  have hInt35 : (2001973862873868307 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (2001973862873868307 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (37050554062500000 : Int) * 2001973862873868307 = (37050554062500000 : Int) * 2001973862873868307 := rfl
  have hBridge38 : ((q11EdgeS000G013082P07AtanReduced - ((q11EdgeS000G013082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G013082P07AtanReduced * ((q11EdgeS000G013082P07AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G013082P07AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G013082P07AtanDown_exact : rdn q11EdgeS000G013082P07AtanRatio = q11EdgeS000G013082P07AtanDown := by
  have hBridge1 : q11EdgeS000G013082P07AtanRatio = N3.frac (37050554062500000) (2001973862873868307) := rfl
  have hInt2 : 0 < (2001973862873868307 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (20348674756 : Int) * 2001973862873868307 ≤ (37050554062500000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1628775009280641908 rfl
  have hInt4 : (37050554062500000 : Int) * 1099511627776 < ((20348674756 : Int)+1) * 2001973862873868307 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 373198853593226398 rfl
  have hBridge5 : (rdn q11EdgeS000G013082P07AtanRatio) = N3.frac (20348674756) 1099511627776 := root129_rdn_cert (20348674756 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G013082P07AtanDown = N3.frac (5087168689) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (20348674756 : Int) * 274877906944 = (5087168689 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G013082P07AtanRatio) = q11EdgeS000G013082P07AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G013082P07AtanUp_exact : rup q11EdgeS000G013082P07AtanRatio = q11EdgeS000G013082P07AtanUp := by
  have hBridge1 : q11EdgeS000G013082P07AtanRatio = N3.frac (37050554062500000) (2001973862873868307) := rfl
  have hInt2 : 0 < (2001973862873868307 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((20348674757 : Int)-1) * 2001973862873868307 < (37050554062500000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1628775009280641907 rfl
  have hInt4 : (37050554062500000 : Int) * 1099511627776 ≤ (20348674757 : Int) * 2001973862873868307 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 373198853593226399 rfl
  have hBridge5 : (rup q11EdgeS000G013082P07AtanRatio) = N3.frac (20348674757) 1099511627776 := root129_rup_cert (20348674757 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G013082P07AtanUp = N3.frac (20348674757) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (20348674757 : Int) * 1099511627776 = (20348674757 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G013082P07AtanRatio) = q11EdgeS000G013082P07AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G013082P07AtanH0 : Rat := ((8532022956254238679231590215314447301262524385088830636188598636425739309541894103142166798487934304133399223748440613 : Rat) / (3465 * 2 ^ 380))
def q11EdgeS000G013082P07AtanH1 : Rat := ((37636690591179306949938889855270600658121859955860039369001004814318466968097006506501822470587 : Rat) / (3465 * 2 ^ 304))
def q11EdgeS000G013082P07AtanH2 : Rat := ((298858774545040631275050904167852376004151654131050578333878333856108133 : Rat) / (3465 * 2 ^ 228))
def q11EdgeS000G013082P07AtanH3 : Rat := ((565039563974763594233888827719712088912758011775 : Rat) / (693 * 2 ^ 152))
def q11EdgeS000G013082P07AtanH4 : Rat := ((830903587417624479802007 : Rat) / (99 * 2 ^ 76))
def q11EdgeS000G013082P07AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G013082P07AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G013082P07AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G013082P07AtanP1 : Rat := ((25879285270341978721 : Rat) / (1 * 2 ^ 76))
def q11EdgeS000G013082P07AtanP2 : Rat := ((669737406103739302654174428785616795841 : Rat) / (1 * 2 ^ 152))
def q11EdgeS000G013082P07AtanP3 : Rat := ((17332325388777544568643462558921383208939599377107823299361 : Rat) / (1 * 2 ^ 228))
def q11EdgeS000G013082P07AtanP4 : Rat := ((448548193134565018930473236927995847598047228249031706674151657803479474897281 : Rat) / (1 * 2 ^ 304))
def q11EdgeS000G013082P07AtanP5 : Rat := ((11608106647625857559659686720625087014854674503844385251509532620076540477152202526525993762757601 : Rat) / (1 * 2 ^ 380))
def q11EdgeS000G013082P07AtanP6 : Rat := ((300409503382462661479405765216668020435976900655838267199291905250673813527645320627262174598998986060079091823008321 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS000G013082P07AtanH6_exact : hsum (-q11EdgeS000G013082P07AtanDown ^ 2) 6 0 = q11EdgeS000G013082P07AtanH6 := by
  have hBridge1 : q11EdgeS000G013082P07AtanDown = N3.frac (5087168689) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5087168689 : Int) * (5087168689 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (25879285270341978721 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G013082P07AtanDown * q11EdgeS000G013082P07AtanDown) = N3.frac (25879285270341978721) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G013082P07AtanDown ^ 2) = (q11EdgeS000G013082P07AtanDown * q11EdgeS000G013082P07AtanDown) := pow_two q11EdgeS000G013082P07AtanDown
  have hBridge8 : (q11EdgeS000G013082P07AtanDown ^ 2) = N3.frac (25879285270341978721) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G013082P07AtanDown ^ 2)) = N3.frac (-25879285270341978721) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (25879285270341978721) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G013082P07AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G013082P07AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G013082P07AtanH5_exact : hsum (-q11EdgeS000G013082P07AtanDown ^ 2) 5 1 = q11EdgeS000G013082P07AtanH5 := by
  have hBridge1 : q11EdgeS000G013082P07AtanDown = N3.frac (5087168689) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5087168689 : Int) * (5087168689 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (25879285270341978721 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G013082P07AtanDown * q11EdgeS000G013082P07AtanDown) = N3.frac (25879285270341978721) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G013082P07AtanDown ^ 2) = (q11EdgeS000G013082P07AtanDown * q11EdgeS000G013082P07AtanDown) := pow_two q11EdgeS000G013082P07AtanDown
  have hBridge8 : (q11EdgeS000G013082P07AtanDown ^ 2) = N3.frac (25879285270341978721) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G013082P07AtanDown ^ 2)) = N3.frac (-25879285270341978721) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (25879285270341978721) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G013082P07AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G013082P07AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-25879285270341978721 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G013082P07AtanDown ^ 2)) * q11EdgeS000G013082P07AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G013082P07AtanDown ^ 2)) * q11EdgeS000G013082P07AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G013082P07AtanDown ^ 2)) * q11EdgeS000G013082P07AtanH6)) = q11EdgeS000G013082P07AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G013082P07AtanDown ^ 2) 5 0 q11EdgeS000G013082P07AtanH6 q11EdgeS000G013082P07AtanH5 q11EdgeS000G013082P07AtanH6_exact hBridge33
private theorem root158SharedFracBridge_e8dbbdafa39b13fe : q11EdgeS000G013082P07AtanH4 = N3.frac (830903587417624479802007) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS000G013082P07AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G013082P07AtanH4_exact : hsum (-q11EdgeS000G013082P07AtanDown ^ 2) 4 2 = q11EdgeS000G013082P07AtanH4 := by
  have hBridge1 : q11EdgeS000G013082P07AtanDown = N3.frac (5087168689) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5087168689 : Int) * (5087168689 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (25879285270341978721 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G013082P07AtanDown * q11EdgeS000G013082P07AtanDown) = N3.frac (25879285270341978721) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G013082P07AtanDown ^ 2) = (q11EdgeS000G013082P07AtanDown * q11EdgeS000G013082P07AtanDown) := pow_two q11EdgeS000G013082P07AtanDown
  have hBridge8 : (q11EdgeS000G013082P07AtanDown ^ 2) = N3.frac (25879285270341978721) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G013082P07AtanDown ^ 2)) = N3.frac (-25879285270341978721) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (25879285270341978721) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G013082P07AtanH4 = N3.frac (830903587417624479802007) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_e8dbbdafa39b13fe
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G013082P07AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-25879285270341978721 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-25879285270341978721 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G013082P07AtanDown ^ 2)) * q11EdgeS000G013082P07AtanH5) = N3.frac (-25879285270341978721) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-25879285270341978721 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (830903587417624479802007 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G013082P07AtanDown ^ 2)) * q11EdgeS000G013082P07AtanH5)) = N3.frac (830903587417624479802007) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (830903587417624479802007 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (830903587417624479802007 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G013082P07AtanDown ^ 2)) * q11EdgeS000G013082P07AtanH5)) = q11EdgeS000G013082P07AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G013082P07AtanDown ^ 2) 4 1 q11EdgeS000G013082P07AtanH5 q11EdgeS000G013082P07AtanH4 q11EdgeS000G013082P07AtanH5_exact hBridge33
private theorem root158SharedFracBridge_81e53286b5d35371 : q11EdgeS000G013082P07AtanH3 = N3.frac (565039563974763594233888827719712088912758011775) (((693 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS000G013082P07AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G013082P07AtanH3_exact : hsum (-q11EdgeS000G013082P07AtanDown ^ 2) 3 3 = q11EdgeS000G013082P07AtanH3 := by
  have hBridge1 : q11EdgeS000G013082P07AtanDown = N3.frac (5087168689) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5087168689 : Int) * (5087168689 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (25879285270341978721 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G013082P07AtanDown * q11EdgeS000G013082P07AtanDown) = N3.frac (25879285270341978721) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G013082P07AtanDown ^ 2) = (q11EdgeS000G013082P07AtanDown * q11EdgeS000G013082P07AtanDown) := pow_two q11EdgeS000G013082P07AtanDown
  have hBridge8 : (q11EdgeS000G013082P07AtanDown ^ 2) = N3.frac (25879285270341978721) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G013082P07AtanDown ^ 2)) = N3.frac (-25879285270341978721) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (25879285270341978721) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G013082P07AtanH3 = N3.frac (565039563974763594233888827719712088912758011775) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_81e53286b5d35371
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G013082P07AtanH4 = N3.frac (830903587417624479802007) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_e8dbbdafa39b13fe
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-25879285270341978721 : Int) * (830903587417624479802007 : Int) * (((99 * 2 ^ 152 : Nat) : Int) : Int) = (-21503190970931237884630883183997870687093047 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G013082P07AtanDown ^ 2)) * q11EdgeS000G013082P07AtanH4) = N3.frac (-21503190970931237884630883183997870687093047) (((99 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 152 : Nat) : Int) + (-21503190970931237884630883183997870687093047 : Int) * 7) * (((693 * 2 ^ 152 : Nat) : Int) : Int) = (565039563974763594233888827719712088912758011775 : Int) * 7 * ((99 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G013082P07AtanDown ^ 2)) * q11EdgeS000G013082P07AtanH4)) = N3.frac (565039563974763594233888827719712088912758011775) (((693 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (565039563974763594233888827719712088912758011775 : Int) * ((693 * 2 ^ 152 : Nat) : Int) = (565039563974763594233888827719712088912758011775 : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G013082P07AtanDown ^ 2)) * q11EdgeS000G013082P07AtanH4)) = q11EdgeS000G013082P07AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G013082P07AtanDown ^ 2) 3 2 q11EdgeS000G013082P07AtanH4 q11EdgeS000G013082P07AtanH3 q11EdgeS000G013082P07AtanH4_exact hBridge33
private theorem root158SharedFracBridge_5d7e44092abe57d1 : q11EdgeS000G013082P07AtanH2 = N3.frac (298858774545040631275050904167852376004151654131050578333878333856108133) (((3465 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS000G013082P07AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G013082P07AtanH2_exact : hsum (-q11EdgeS000G013082P07AtanDown ^ 2) 2 4 = q11EdgeS000G013082P07AtanH2 := by
  have hBridge1 : q11EdgeS000G013082P07AtanDown = N3.frac (5087168689) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5087168689 : Int) * (5087168689 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (25879285270341978721 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G013082P07AtanDown * q11EdgeS000G013082P07AtanDown) = N3.frac (25879285270341978721) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G013082P07AtanDown ^ 2) = (q11EdgeS000G013082P07AtanDown * q11EdgeS000G013082P07AtanDown) := pow_two q11EdgeS000G013082P07AtanDown
  have hBridge8 : (q11EdgeS000G013082P07AtanDown ^ 2) = N3.frac (25879285270341978721) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G013082P07AtanDown ^ 2)) = N3.frac (-25879285270341978721) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (25879285270341978721) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G013082P07AtanH2 = N3.frac (298858774545040631275050904167852376004151654131050578333878333856108133) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_5d7e44092abe57d1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G013082P07AtanH3 = N3.frac (565039563974763594233888827719712088912758011775) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_81e53286b5d35371
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-25879285270341978721 : Int) * (565039563974763594233888827719712088912758011775 : Int) * (((693 * 2 ^ 228 : Nat) : Int) : Int) = (-14622820065132553643391823404257781027400645215857867319699317439775 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G013082P07AtanDown ^ 2)) * q11EdgeS000G013082P07AtanH3) = N3.frac (-14622820065132553643391823404257781027400645215857867319699317439775) (((693 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 228 : Nat) : Int) + (-14622820065132553643391823404257781027400645215857867319699317439775 : Int) * 5) * (((3465 * 2 ^ 228 : Nat) : Int) : Int) = (298858774545040631275050904167852376004151654131050578333878333856108133 : Int) * 5 * ((693 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G013082P07AtanDown ^ 2)) * q11EdgeS000G013082P07AtanH3)) = N3.frac (298858774545040631275050904167852376004151654131050578333878333856108133) (((3465 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (298858774545040631275050904167852376004151654131050578333878333856108133 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) = (298858774545040631275050904167852376004151654131050578333878333856108133 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G013082P07AtanDown ^ 2)) * q11EdgeS000G013082P07AtanH3)) = q11EdgeS000G013082P07AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G013082P07AtanDown ^ 2) 2 3 q11EdgeS000G013082P07AtanH3 q11EdgeS000G013082P07AtanH2 q11EdgeS000G013082P07AtanH3_exact hBridge33
private theorem root158SharedFracBridge_9a782fa9bf31dae6 : q11EdgeS000G013082P07AtanH1 = N3.frac (37636690591179306949938889855270600658121859955860039369001004814318466968097006506501822470587) (((3465 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS000G013082P07AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G013082P07AtanH1_exact : hsum (-q11EdgeS000G013082P07AtanDown ^ 2) 1 5 = q11EdgeS000G013082P07AtanH1 := by
  have hBridge1 : q11EdgeS000G013082P07AtanDown = N3.frac (5087168689) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5087168689 : Int) * (5087168689 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (25879285270341978721 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G013082P07AtanDown * q11EdgeS000G013082P07AtanDown) = N3.frac (25879285270341978721) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G013082P07AtanDown ^ 2) = (q11EdgeS000G013082P07AtanDown * q11EdgeS000G013082P07AtanDown) := pow_two q11EdgeS000G013082P07AtanDown
  have hBridge8 : (q11EdgeS000G013082P07AtanDown ^ 2) = N3.frac (25879285270341978721) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G013082P07AtanDown ^ 2)) = N3.frac (-25879285270341978721) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (25879285270341978721) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G013082P07AtanH1 = N3.frac (37636690591179306949938889855270600658121859955860039369001004814318466968097006506501822470587) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_9a782fa9bf31dae6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G013082P07AtanH2 = N3.frac (298858774545040631275050904167852376004151654131050578333878333856108133) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_5d7e44092abe57d1
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-25879285270341978721 : Int) * (298858774545040631275050904167852376004151654131050578333878333856108133 : Int) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (-7734251481995924301986466534707758109275959086462542754870689750499451529455823767361037893 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G013082P07AtanDown ^ 2)) * q11EdgeS000G013082P07AtanH2) = N3.frac (-7734251481995924301986466534707758109275959086462542754870689750499451529455823767361037893) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) + (-7734251481995924301986466534707758109275959086462542754870689750499451529455823767361037893 : Int) * 3) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (37636690591179306949938889855270600658121859955860039369001004814318466968097006506501822470587 : Int) * 3 * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G013082P07AtanDown ^ 2)) * q11EdgeS000G013082P07AtanH2)) = N3.frac (37636690591179306949938889855270600658121859955860039369001004814318466968097006506501822470587) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (37636690591179306949938889855270600658121859955860039369001004814318466968097006506501822470587 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) = (37636690591179306949938889855270600658121859955860039369001004814318466968097006506501822470587 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G013082P07AtanDown ^ 2)) * q11EdgeS000G013082P07AtanH2)) = q11EdgeS000G013082P07AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G013082P07AtanDown ^ 2) 1 4 q11EdgeS000G013082P07AtanH2 q11EdgeS000G013082P07AtanH1 q11EdgeS000G013082P07AtanH2_exact hBridge33
private theorem root158SharedFracBridge_06659990b7b8c999 : q11EdgeS000G013082P07AtanH0 = N3.frac (8532022956254238679231590215314447301262524385088830636188598636425739309541894103142166798487934304133399223748440613) (((3465 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS000G013082P07AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G013082P07AtanH0_exact : hsum (-q11EdgeS000G013082P07AtanDown ^ 2) 0 6 = q11EdgeS000G013082P07AtanH0 := by
  have hBridge1 : q11EdgeS000G013082P07AtanDown = N3.frac (5087168689) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5087168689 : Int) * (5087168689 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (25879285270341978721 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G013082P07AtanDown * q11EdgeS000G013082P07AtanDown) = N3.frac (25879285270341978721) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G013082P07AtanDown ^ 2) = (q11EdgeS000G013082P07AtanDown * q11EdgeS000G013082P07AtanDown) := pow_two q11EdgeS000G013082P07AtanDown
  have hBridge8 : (q11EdgeS000G013082P07AtanDown ^ 2) = N3.frac (25879285270341978721) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G013082P07AtanDown ^ 2)) = N3.frac (-25879285270341978721) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (25879285270341978721) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G013082P07AtanH0 = N3.frac (8532022956254238679231590215314447301262524385088830636188598636425739309541894103142166798487934304133399223748440613) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_06659990b7b8c999
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G013082P07AtanH1 = N3.frac (37636690591179306949938889855270600658121859955860039369001004814318466968097006506501822470587) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_9a782fa9bf31dae6
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-25879285270341978721 : Int) * (37636690591179306949938889855270600658121859955860039369001004814318466968097006506501822470587 : Int) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (-974010652440725177589406372904063400056650671342657838953653931224811597970569892235237335580239328786150402379227 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G013082P07AtanDown ^ 2)) * q11EdgeS000G013082P07AtanH1) = N3.frac (-974010652440725177589406372904063400056650671342657838953653931224811597970569892235237335580239328786150402379227) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) + (-974010652440725177589406372904063400056650671342657838953653931224811597970569892235237335580239328786150402379227 : Int) * 1) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (8532022956254238679231590215314447301262524385088830636188598636425739309541894103142166798487934304133399223748440613 : Int) * 1 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G013082P07AtanDown ^ 2)) * q11EdgeS000G013082P07AtanH1)) = N3.frac (8532022956254238679231590215314447301262524385088830636188598636425739309541894103142166798487934304133399223748440613) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8532022956254238679231590215314447301262524385088830636188598636425739309541894103142166798487934304133399223748440613 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) = (8532022956254238679231590215314447301262524385088830636188598636425739309541894103142166798487934304133399223748440613 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G013082P07AtanDown ^ 2)) * q11EdgeS000G013082P07AtanH1)) = q11EdgeS000G013082P07AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G013082P07AtanDown ^ 2) 0 5 q11EdgeS000G013082P07AtanH1 q11EdgeS000G013082P07AtanH0 q11EdgeS000G013082P07AtanH1_exact hBridge33
theorem q11EdgeS000G013082P07AtanP0_exact : (q11EdgeS000G013082P07AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G013082P07AtanP0 := by
  have hBridge1 : q11EdgeS000G013082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G013082P07AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_8aadc67f39ad120a : q11EdgeS000G013082P07AtanP1 = N3.frac (25879285270341978721) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS000G013082P07AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G013082P07AtanP1_exact : (q11EdgeS000G013082P07AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G013082P07AtanP1 := by
  have hBridge1 : q11EdgeS000G013082P07AtanP1 = N3.frac (25879285270341978721) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_8aadc67f39ad120a
  have hBridge2 : q11EdgeS000G013082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G013082P07AtanDown = N3.frac (5087168689) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5087168689 : Int) * (5087168689 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (25879285270341978721 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G013082P07AtanDown * q11EdgeS000G013082P07AtanDown) = N3.frac (25879285270341978721) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G013082P07AtanDown ^ 2) = (q11EdgeS000G013082P07AtanDown * q11EdgeS000G013082P07AtanDown) := pow_two q11EdgeS000G013082P07AtanDown
  have hBridge10 : (q11EdgeS000G013082P07AtanDown ^ 2) = N3.frac (25879285270341978721) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (25879285270341978721 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (25879285270341978721 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G013082P07AtanP0 * (q11EdgeS000G013082P07AtanDown ^ 2)) = N3.frac (25879285270341978721) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (25879285270341978721 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (25879285270341978721 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G013082P07AtanP0 * (q11EdgeS000G013082P07AtanDown ^ 2)) = q11EdgeS000G013082P07AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G013082P07AtanDown ^ 2) 0 q11EdgeS000G013082P07AtanP0 q11EdgeS000G013082P07AtanP1 q11EdgeS000G013082P07AtanP0_exact hBridge19
private theorem root158SharedFracBridge_131356b59ca65b2d : q11EdgeS000G013082P07AtanP2 = N3.frac (669737406103739302654174428785616795841) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS000G013082P07AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G013082P07AtanP2_exact : (q11EdgeS000G013082P07AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G013082P07AtanP2 := by
  have hBridge1 : q11EdgeS000G013082P07AtanP2 = N3.frac (669737406103739302654174428785616795841) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_131356b59ca65b2d
  have hBridge2 : q11EdgeS000G013082P07AtanP1 = N3.frac (25879285270341978721) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_8aadc67f39ad120a
  have hBridge3 : q11EdgeS000G013082P07AtanDown = N3.frac (5087168689) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5087168689 : Int) * (5087168689 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (25879285270341978721 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G013082P07AtanDown * q11EdgeS000G013082P07AtanDown) = N3.frac (25879285270341978721) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G013082P07AtanDown ^ 2) = (q11EdgeS000G013082P07AtanDown * q11EdgeS000G013082P07AtanDown) := pow_two q11EdgeS000G013082P07AtanDown
  have hBridge10 : (q11EdgeS000G013082P07AtanDown ^ 2) = N3.frac (25879285270341978721) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (25879285270341978721 : Int) * (25879285270341978721 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (669737406103739302654174428785616795841 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G013082P07AtanP1 * (q11EdgeS000G013082P07AtanDown ^ 2)) = N3.frac (669737406103739302654174428785616795841) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (669737406103739302654174428785616795841 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (669737406103739302654174428785616795841 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G013082P07AtanP1 * (q11EdgeS000G013082P07AtanDown ^ 2)) = q11EdgeS000G013082P07AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G013082P07AtanDown ^ 2) 1 q11EdgeS000G013082P07AtanP1 q11EdgeS000G013082P07AtanP2 q11EdgeS000G013082P07AtanP1_exact hBridge19
private theorem root158SharedFracBridge_48fc5b8735ee755b : q11EdgeS000G013082P07AtanP3 = N3.frac (17332325388777544568643462558921383208939599377107823299361) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS000G013082P07AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G013082P07AtanP3_exact : (q11EdgeS000G013082P07AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G013082P07AtanP3 := by
  have hBridge1 : q11EdgeS000G013082P07AtanP3 = N3.frac (17332325388777544568643462558921383208939599377107823299361) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_48fc5b8735ee755b
  have hBridge2 : q11EdgeS000G013082P07AtanP2 = N3.frac (669737406103739302654174428785616795841) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_131356b59ca65b2d
  have hBridge3 : q11EdgeS000G013082P07AtanDown = N3.frac (5087168689) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5087168689 : Int) * (5087168689 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (25879285270341978721 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G013082P07AtanDown * q11EdgeS000G013082P07AtanDown) = N3.frac (25879285270341978721) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G013082P07AtanDown ^ 2) = (q11EdgeS000G013082P07AtanDown * q11EdgeS000G013082P07AtanDown) := pow_two q11EdgeS000G013082P07AtanDown
  have hBridge10 : (q11EdgeS000G013082P07AtanDown ^ 2) = N3.frac (25879285270341978721) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (669737406103739302654174428785616795841 : Int) * (25879285270341978721 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (17332325388777544568643462558921383208939599377107823299361 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G013082P07AtanP2 * (q11EdgeS000G013082P07AtanDown ^ 2)) = N3.frac (17332325388777544568643462558921383208939599377107823299361) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (17332325388777544568643462558921383208939599377107823299361 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (17332325388777544568643462558921383208939599377107823299361 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G013082P07AtanP2 * (q11EdgeS000G013082P07AtanDown ^ 2)) = q11EdgeS000G013082P07AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G013082P07AtanDown ^ 2) 2 q11EdgeS000G013082P07AtanP2 q11EdgeS000G013082P07AtanP3 q11EdgeS000G013082P07AtanP2_exact hBridge19
private theorem root158SharedFracBridge_23761d62874f30a6 : q11EdgeS000G013082P07AtanP4 = N3.frac (448548193134565018930473236927995847598047228249031706674151657803479474897281) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS000G013082P07AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G013082P07AtanP4_exact : (q11EdgeS000G013082P07AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G013082P07AtanP4 := by
  have hBridge1 : q11EdgeS000G013082P07AtanP4 = N3.frac (448548193134565018930473236927995847598047228249031706674151657803479474897281) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_23761d62874f30a6
  have hBridge2 : q11EdgeS000G013082P07AtanP3 = N3.frac (17332325388777544568643462558921383208939599377107823299361) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_48fc5b8735ee755b
  have hBridge3 : q11EdgeS000G013082P07AtanDown = N3.frac (5087168689) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5087168689 : Int) * (5087168689 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (25879285270341978721 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G013082P07AtanDown * q11EdgeS000G013082P07AtanDown) = N3.frac (25879285270341978721) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G013082P07AtanDown ^ 2) = (q11EdgeS000G013082P07AtanDown * q11EdgeS000G013082P07AtanDown) := pow_two q11EdgeS000G013082P07AtanDown
  have hBridge10 : (q11EdgeS000G013082P07AtanDown ^ 2) = N3.frac (25879285270341978721) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (17332325388777544568643462558921383208939599377107823299361 : Int) * (25879285270341978721 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (448548193134565018930473236927995847598047228249031706674151657803479474897281 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G013082P07AtanP3 * (q11EdgeS000G013082P07AtanDown ^ 2)) = N3.frac (448548193134565018930473236927995847598047228249031706674151657803479474897281) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (448548193134565018930473236927995847598047228249031706674151657803479474897281 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (448548193134565018930473236927995847598047228249031706674151657803479474897281 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G013082P07AtanP3 * (q11EdgeS000G013082P07AtanDown ^ 2)) = q11EdgeS000G013082P07AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G013082P07AtanDown ^ 2) 3 q11EdgeS000G013082P07AtanP3 q11EdgeS000G013082P07AtanP4 q11EdgeS000G013082P07AtanP3_exact hBridge19
private theorem root158SharedFracBridge_2c436e099cb549f6 : q11EdgeS000G013082P07AtanP5 = N3.frac (11608106647625857559659686720625087014854674503844385251509532620076540477152202526525993762757601) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS000G013082P07AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G013082P07AtanP5_exact : (q11EdgeS000G013082P07AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G013082P07AtanP5 := by
  have hBridge1 : q11EdgeS000G013082P07AtanP5 = N3.frac (11608106647625857559659686720625087014854674503844385251509532620076540477152202526525993762757601) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_2c436e099cb549f6
  have hBridge2 : q11EdgeS000G013082P07AtanP4 = N3.frac (448548193134565018930473236927995847598047228249031706674151657803479474897281) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_23761d62874f30a6
  have hBridge3 : q11EdgeS000G013082P07AtanDown = N3.frac (5087168689) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5087168689 : Int) * (5087168689 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (25879285270341978721 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G013082P07AtanDown * q11EdgeS000G013082P07AtanDown) = N3.frac (25879285270341978721) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G013082P07AtanDown ^ 2) = (q11EdgeS000G013082P07AtanDown * q11EdgeS000G013082P07AtanDown) := pow_two q11EdgeS000G013082P07AtanDown
  have hBridge10 : (q11EdgeS000G013082P07AtanDown ^ 2) = N3.frac (25879285270341978721) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (448548193134565018930473236927995847598047228249031706674151657803479474897281 : Int) * (25879285270341978721 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (11608106647625857559659686720625087014854674503844385251509532620076540477152202526525993762757601 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G013082P07AtanP4 * (q11EdgeS000G013082P07AtanDown ^ 2)) = N3.frac (11608106647625857559659686720625087014854674503844385251509532620076540477152202526525993762757601) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11608106647625857559659686720625087014854674503844385251509532620076540477152202526525993762757601 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (11608106647625857559659686720625087014854674503844385251509532620076540477152202526525993762757601 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G013082P07AtanP4 * (q11EdgeS000G013082P07AtanDown ^ 2)) = q11EdgeS000G013082P07AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G013082P07AtanDown ^ 2) 4 q11EdgeS000G013082P07AtanP4 q11EdgeS000G013082P07AtanP5 q11EdgeS000G013082P07AtanP4_exact hBridge19
private theorem root158SharedFracBridge_45b5e3be21bd650c : q11EdgeS000G013082P07AtanP6 = N3.frac (300409503382462661479405765216668020435976900655838267199291905250673813527645320627262174598998986060079091823008321) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS000G013082P07AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G013082P07AtanP6_exact : (q11EdgeS000G013082P07AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G013082P07AtanP6 := by
  have hBridge1 : q11EdgeS000G013082P07AtanP6 = N3.frac (300409503382462661479405765216668020435976900655838267199291905250673813527645320627262174598998986060079091823008321) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_45b5e3be21bd650c
  have hBridge2 : q11EdgeS000G013082P07AtanP5 = N3.frac (11608106647625857559659686720625087014854674503844385251509532620076540477152202526525993762757601) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_2c436e099cb549f6
  have hBridge3 : q11EdgeS000G013082P07AtanDown = N3.frac (5087168689) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5087168689 : Int) * (5087168689 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (25879285270341978721 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G013082P07AtanDown * q11EdgeS000G013082P07AtanDown) = N3.frac (25879285270341978721) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G013082P07AtanDown ^ 2) = (q11EdgeS000G013082P07AtanDown * q11EdgeS000G013082P07AtanDown) := pow_two q11EdgeS000G013082P07AtanDown
  have hBridge10 : (q11EdgeS000G013082P07AtanDown ^ 2) = N3.frac (25879285270341978721) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (11608106647625857559659686720625087014854674503844385251509532620076540477152202526525993762757601 : Int) * (25879285270341978721 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (300409503382462661479405765216668020435976900655838267199291905250673813527645320627262174598998986060079091823008321 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G013082P07AtanP5 * (q11EdgeS000G013082P07AtanDown ^ 2)) = N3.frac (300409503382462661479405765216668020435976900655838267199291905250673813527645320627262174598998986060079091823008321) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (300409503382462661479405765216668020435976900655838267199291905250673813527645320627262174598998986060079091823008321 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (300409503382462661479405765216668020435976900655838267199291905250673813527645320627262174598998986060079091823008321 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G013082P07AtanP5 * (q11EdgeS000G013082P07AtanDown ^ 2)) = q11EdgeS000G013082P07AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G013082P07AtanDown ^ 2) 5 q11EdgeS000G013082P07AtanP5 q11EdgeS000G013082P07AtanP6 q11EdgeS000G013082P07AtanP5_exact hBridge19
def q11EdgeS000G013082P07AtanSeries : QI := ⟨((42633518598949198255995887850505196042317695059790524081684487291041866312561853704983928255486878529250013972766533078110566488183865035390530666947591 : Rat) / (45045 * 2 ^ 494)), ((42633518601044587077503797703501063815849169773018004377244216511425904230881488772678582171551375514574885832293033702293148269298377225286048478338041 : Rat) / (45045 * 2 ^ 494))⟩
def q11EdgeS000G013082P07AtanShifted : QI := ⟨((42633518598949198255995887850505196042317695059790524081684487291041866312561853704983928255486878529250013972766533078110566488183865035390530666947591 : Rat) / (45045 * 2 ^ 494)), ((42633518601044587077503797703501063815849169773018004377244216511425904230881488772678582171551375514574885832293033702293148269298377225286048478338041 : Rat) / (45045 * 2 ^ 494))⟩
def q11EdgeS000G013082P07AtanPositive : QI := ⟨((68213100610416566052070094116219853307330602787091169744352755966781054041108668221424409812098617995361678471181326147066214878965087178842047040811930542419805883563 : Rat) / (859165191650390625 * 2 ^ 494)), ((68213100610456532422328948633636552266853963227558335082741978551423412968234548624559205711764978204851851425250045833259083137746507915496556375535443620409156416341 : Rat) / (859165191650390625 * 2 ^ 494))⟩
def q11EdgeS000G013082P07AtanValue : QI := ⟨((1706762474149 : Rat) / 1099511627776), ((1706762474151 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_923f2ba622239edb : q11EdgeS000G013082P07AtanSeries.lo = N3.frac (42633518598949198255995887850505196042317695059790524081684487291041866312561853704983928255486878529250013972766533078110566488183865035390530666947591) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G013082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_91e28b35dbbc10d6 : q11EdgeS000G013082P07AtanSeries.hi = N3.frac (42633518601044587077503797703501063815849169773018004377244216511425904230881488772678582171551375514574885832293033702293148269298377225286048478338041) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G013082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G013082P07AtanSeries_exact : atser q11EdgeS000G013082P07AtanRatio = q11EdgeS000G013082P07AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G013082P07AtanRatio q11EdgeS000G013082P07AtanDown q11EdgeS000G013082P07AtanUp q11EdgeS000G013082P07AtanH0 q11EdgeS000G013082P07AtanP6 q11EdgeS000G013082P07AtanSeries
    q11EdgeS000G013082P07AtanDown_exact q11EdgeS000G013082P07AtanUp_exact q11EdgeS000G013082P07AtanH0_exact q11EdgeS000G013082P07AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G013082P07AtanDown = N3.frac (5087168689) (274877906944) := rfl
  have hBridge5 : q11EdgeS000G013082P07AtanUp = N3.frac (20348674757) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G013082P07AtanH0 = N3.frac (8532022956254238679231590215314447301262524385088830636188598636425739309541894103142166798487934304133399223748440613) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_06659990b7b8c999
  have hBridge7 : q11EdgeS000G013082P07AtanP6 = N3.frac (300409503382462661479405765216668020435976900655838267199291905250673813527645320627262174598998986060079091823008321) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_45b5e3be21bd650c
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt10 : (0 : Int) * 274877906944 ≤ (5087168689 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5087168689 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G013082P07AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (5087168689 : Int) * (8532022956254238679231590215314447301262524385088830636188598636425739309541894103142166798487934304133399223748440613 : Int) * (((3465 * 2 ^ 418 : Nat) : Int) : Int) = (43403840036885779732519660323026424600323264220922877696042589282013115889178002615258567452883191936276431810189972299029566357 : Int) * 274877906944 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G013082P07AtanDown * q11EdgeS000G013082P07AtanH0) = N3.frac (43403840036885779732519660323026424600323264220922877696042589282013115889178002615258567452883191936276431810189972299029566357) (((3465 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (5087168689 : Int) * (300409503382462661479405765216668020435976900655838267199291905250673813527645320627262174598998986060079091823008321 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (1528233819485303643189639427136318854469513818143643997944253503362382520330061910992373974414078772627581828785563860377661169 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G013082P07AtanDown * q11EdgeS000G013082P07AtanP6) = N3.frac (1528233819485303643189639427136318854469513818143643997944253503362382520330061910992373974414078772627581828785563860377661169) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1528233819485303643189639427136318854469513818143643997944253503362382520330061910992373974414078772627581828785563860377661169 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (1528233819485303643189639427136318854469513818143643997944253503362382520330061910992373974414078772627581828785563860377661169 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G013082P07AtanDown * q11EdgeS000G013082P07AtanP6) / (13 : Rat)) = N3.frac (1528233819485303643189639427136318854469513818143643997944253503362382520330061910992373974414078772627581828785563860377661169) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((43403840036885779732519660323026424600323264220922877696042589282013115889178002615258567452883191936276431810189972299029566357 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (1528233819485303643189639427136318854469513818143643997944253503362382520330061910992373974414078772627581828785563860377661169 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (42633518598949198255995887850505196042317695059790524081684487291041866312561853704983928255486878529250013972766533078110566488183865035390530666947591 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G013082P07AtanDown * q11EdgeS000G013082P07AtanH0) - ((q11EdgeS000G013082P07AtanDown * q11EdgeS000G013082P07AtanP6) / (13 : Rat))) = N3.frac (42633518598949198255995887850505196042317695059790524081684487291041866312561853704983928255486878529250013972766533078110566488183865035390530666947591) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((43403840036885779732519660323026424600323264220922877696042589282013115889178002615258567452883191936276431810189972299029566357 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (1528233819485303643189639427136318854469513818143643997944253503362382520330061910992373974414078772627581828785563860377661169 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (42633518598949198256006478510874229196564999261020578771345961021801601765467607381762229566352765858293191124409222644004875630257348992942947858848761 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G013082P07AtanDown * q11EdgeS000G013082P07AtanH0) + ((q11EdgeS000G013082P07AtanDown * q11EdgeS000G013082P07AtanP6) / (13 : Rat))) = N3.frac (42633518598949198256006478510874229196564999261020578771345961021801601765467607381762229566352765858293191124409222644004875630257348992942947858848761) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((20348674757 : Int) * 274877906944 - (5087168689 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge43 : (q11EdgeS000G013082P07AtanUp - q11EdgeS000G013082P07AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((42633518598949198256006478510874229196564999261020578771345961021801601765467607381762229566352765858293191124409222644004875630257348992942947858848761 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 494 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (42633518601044587077503797703501063815849169773018004377244216511425904230881488772678582171551375514574885832293033702293148269298377225286048478338041 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G013082P07AtanDown * q11EdgeS000G013082P07AtanH0) + ((q11EdgeS000G013082P07AtanDown * q11EdgeS000G013082P07AtanP6) / (13 : Rat))) + (q11EdgeS000G013082P07AtanUp - q11EdgeS000G013082P07AtanDown)) = N3.frac (42633518601044587077503797703501063815849169773018004377244216511425904230881488772678582171551375514574885832293033702293148269298377225286048478338041) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G013082P07AtanSeries.lo = N3.frac (42633518598949198255995887850505196042317695059790524081684487291041866312561853704983928255486878529250013972766533078110566488183865035390530666947591) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_923f2ba622239edb
  have hBridge52 : q11EdgeS000G013082P07AtanSeries.hi = N3.frac (42633518601044587077503797703501063815849169773018004377244216511425904230881488772678582171551375514574885832293033702293148269298377225286048478338041) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_91e28b35dbbc10d6
  have hInt53 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (42633518598949198255995887850505196042317695059790524081684487291041866312561853704983928255486878529250013972766533078110566488183865035390530666947591 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (42633518598949198255995887850505196042317695059790524081684487291041866312561853704983928255486878529250013972766533078110566488183865035390530666947591 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G013082P07AtanDown * q11EdgeS000G013082P07AtanH0) - ((q11EdgeS000G013082P07AtanDown * q11EdgeS000G013082P07AtanP6) / (13 : Rat))) = q11EdgeS000G013082P07AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (42633518601044587077503797703501063815849169773018004377244216511425904230881488772678582171551375514574885832293033702293148269298377225286048478338041 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (42633518601044587077503797703501063815849169773018004377244216511425904230881488772678582171551375514574885832293033702293148269298377225286048478338041 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G013082P07AtanDown * q11EdgeS000G013082P07AtanH0) + ((q11EdgeS000G013082P07AtanDown * q11EdgeS000G013082P07AtanP6) / (13 : Rat))) + (q11EdgeS000G013082P07AtanUp - q11EdgeS000G013082P07AtanDown)) = q11EdgeS000G013082P07AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_cfd561f67211eb10 : q11EdgeS000G013082P07AtanShifted.lo = N3.frac (42633518598949198255995887850505196042317695059790524081684487291041866312561853704983928255486878529250013972766533078110566488183865035390530666947591) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G013082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_65343bd813480642 : q11EdgeS000G013082P07AtanShifted.hi = N3.frac (42633518601044587077503797703501063815849169773018004377244216511425904230881488772678582171551375514574885832293033702293148269298377225286048478338041) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G013082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G013082P07AtanShifted_exact : atanS q11EdgeS000G013082P07AtanReduced = q11EdgeS000G013082P07AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G013082P07AtanReduced q11EdgeS000G013082P07AtanRatio q11EdgeS000G013082P07AtanIndex q11EdgeS000G013082P07AtanSeries q11EdgeS000G013082P07AtanShifted
    q11EdgeS000G013082P07AtanIndex_exact q11EdgeS000G013082P07AtanRatio_exact q11EdgeS000G013082P07AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G013082P07AtanSeries.lo = N3.frac (42633518598949198255995887850505196042317695059790524081684487291041866312561853704983928255486878529250013972766533078110566488183865035390530666947591) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_923f2ba622239edb
  have hBridge5 : q11EdgeS000G013082P07AtanSeries.hi = N3.frac (42633518601044587077503797703501063815849169773018004377244216511425904230881488772678582171551375514574885832293033702293148269298377225286048478338041) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_91e28b35dbbc10d6
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (42633518598949198255995887850505196042317695059790524081684487291041866312561853704983928255486878529250013972766533078110566488183865035390530666947591 : Int) * 1) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (42633518598949198255995887850505196042317695059790524081684487291041866312561853704983928255486878529250013972766533078110566488183865035390530666947591 : Int) * 1 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G013082P07AtanSeries.lo) = N3.frac (42633518598949198255995887850505196042317695059790524081684487291041866312561853704983928255486878529250013972766533078110566488183865035390530666947591) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (42633518601044587077503797703501063815849169773018004377244216511425904230881488772678582171551375514574885832293033702293148269298377225286048478338041 : Int) * 1) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (42633518601044587077503797703501063815849169773018004377244216511425904230881488772678582171551375514574885832293033702293148269298377225286048478338041 : Int) * 1 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G013082P07AtanSeries.hi) = N3.frac (42633518601044587077503797703501063815849169773018004377244216511425904230881488772678582171551375514574885832293033702293148269298377225286048478338041) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G013082P07AtanShifted.lo = N3.frac (42633518598949198255995887850505196042317695059790524081684487291041866312561853704983928255486878529250013972766533078110566488183865035390530666947591) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_cfd561f67211eb10
  have hBridge17 : q11EdgeS000G013082P07AtanShifted.hi = N3.frac (42633518601044587077503797703501063815849169773018004377244216511425904230881488772678582171551375514574885832293033702293148269298377225286048478338041) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_65343bd813480642
  have hInt18 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (42633518598949198255995887850505196042317695059790524081684487291041866312561853704983928255486878529250013972766533078110566488183865035390530666947591 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (42633518598949198255995887850505196042317695059790524081684487291041866312561853704983928255486878529250013972766533078110566488183865035390530666947591 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G013082P07AtanSeries.lo) = q11EdgeS000G013082P07AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (42633518601044587077503797703501063815849169773018004377244216511425904230881488772678582171551375514574885832293033702293148269298377225286048478338041 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (42633518601044587077503797703501063815849169773018004377244216511425904230881488772678582171551375514574885832293033702293148269298377225286048478338041 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G013082P07AtanSeries.hi) = q11EdgeS000G013082P07AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G013082P07AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_23144f0a582a854f : q11EdgeS000G013082P07AtanPositive.lo = N3.frac (68213100610416566052070094116219853307330602787091169744352755966781054041108668221424409812098617995361678471181326147066214878965087178842047040811930542419805883563) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G013082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_28e0217c086d38b8 : q11EdgeS000G013082P07AtanPositive.hi = N3.frac (68213100610456532422328948633636552266853963227558335082741978551423412968234548624559205711764978204851851425250045833259083137746507915496556375535443620409156416341) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G013082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G013082P07AtanPositive_exact : atanP q11EdgeS000G013082P07AtanMagnitude = q11EdgeS000G013082P07AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G013082P07AtanMagnitude q11EdgeS000G013082P07AtanReduced q11EdgeS000G013082P07AtanShifted q11EdgeS000G013082P07AtanPositive
    q11EdgeS000G013082P07AtanReduced_exact q11EdgeS000G013082P07AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G013082P07AtanMagnitude = N3.frac (2001973862873868307) (37050554062500000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (37050554062500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 37050554062499999 rfl
  have hInt7 : (1 : Int) * 37050554062500000 < (2001973862873868307 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1964923308811368306 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G013082P07AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G013082P07AtanShifted.lo = N3.frac (42633518598949198255995887850505196042317695059790524081684487291041866312561853704983928255486878529250013972766533078110566488183865035390530666947591) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_cfd561f67211eb10
  have hBridge24 : q11EdgeS000G013082P07AtanShifted.hi = N3.frac (42633518601044587077503797703501063815849169773018004377244216511425904230881488772678582171551375514574885832293033702293148269298377225286048478338041) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_65343bd813480642
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) - (42633518601044587077503797703501063815849169773018004377244216511425904230881488772678582171551375514574885832293033702293148269298377225286048478338041 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) = (68213100610416566052070094116219853307330602787091169744352755966781054041108668221424409812098617995361678471181326147066214878965087178842047040811930542419805883563 : Int) * 100000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G013082P07AtanShifted.hi) = N3.frac (68213100610416566052070094116219853307330602787091169744352755966781054041108668221424409812098617995361678471181326147066214878965087178842047040811930542419805883563) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) - (42633518598949198255995887850505196042317695059790524081684487291041866312561853704983928255486878529250013972766533078110566488183865035390530666947591 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) = (68213100610456532422328948633636552266853963227558335082741978551423412968234548624559205711764978204851851425250045833259083137746507915496556375535443620409156416341 : Int) * 200000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G013082P07AtanShifted.lo) = N3.frac (68213100610456532422328948633636552266853963227558335082741978551423412968234548624559205711764978204851851425250045833259083137746507915496556375535443620409156416341) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G013082P07AtanPositive.lo = N3.frac (68213100610416566052070094116219853307330602787091169744352755966781054041108668221424409812098617995361678471181326147066214878965087178842047040811930542419805883563) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_23144f0a582a854f
  have hBridge46 : q11EdgeS000G013082P07AtanPositive.hi = N3.frac (68213100610456532422328948633636552266853963227558335082741978551423412968234548624559205711764978204851851425250045833259083137746507915496556375535443620409156416341) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_28e0217c086d38b8
  have hInt47 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (68213100610416566052070094116219853307330602787091169744352755966781054041108668221424409812098617995361678471181326147066214878965087178842047040811930542419805883563 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) = (68213100610416566052070094116219853307330602787091169744352755966781054041108668221424409812098617995361678471181326147066214878965087178842047040811930542419805883563 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G013082P07AtanShifted.hi) = q11EdgeS000G013082P07AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (68213100610456532422328948633636552266853963227558335082741978551423412968234548624559205711764978204851851425250045833259083137746507915496556375535443620409156416341 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) = (68213100610456532422328948633636552266853963227558335082741978551423412968234548624559205711764978204851851425250045833259083137746507915496556375535443620409156416341 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G013082P07AtanShifted.lo) = q11EdgeS000G013082P07AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G013082P07AtanValue_exact : atanI q11EdgeS000G013082P07AtanArgument = q11EdgeS000G013082P07AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G013082P07AtanArgument q11EdgeS000G013082P07AtanMagnitude q11EdgeS000G013082P07AtanPositive q11EdgeS000G013082P07AtanValue
    q11EdgeS000G013082P07AtanMagnitude_exact q11EdgeS000G013082P07AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G013082P07AtanArgument = N3.frac (2001973862873868307) (37050554062500000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (37050554062500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 37050554062499999 rfl
  have hInt7 : (0 : Int) * 37050554062500000 ≤ (2001973862873868307 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2001973862873868307 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G013082P07AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G013082P07AtanPositive.lo = N3.frac (68213100610416566052070094116219853307330602787091169744352755966781054041108668221424409812098617995361678471181326147066214878965087178842047040811930542419805883563) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_23144f0a582a854f
  have hBridge10 : q11EdgeS000G013082P07AtanPositive.hi = N3.frac (68213100610456532422328948633636552266853963227558335082741978551423412968234548624559205711764978204851851425250045833259083137746507915496556375535443620409156416341) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_28e0217c086d38b8
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1706762474149 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) ≤ (68213100610416566052070094116219853307330602787091169744352755966781054041108668221424409812098617995361678471181326147066214878965087178842047040811930542419805883563 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 10197071344973687832342476073687944787364639064738185778116890425655929250885783599516930880625764991673303421224696496297364160423380872285630442651384978296052645888 rfl
  have hInt13 : (68213100610416566052070094116219853307330602787091169744352755966781054041108668221424409812098617995361678471181326147066214878965087178842047040811930542419805883563 : Int) * 1099511627776 < ((1706762474149 : Int)+1) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 33746417232833771562215038681322422788399611977869197187648961213820592616344323387457815498278921208606197863888978918804340234724600631346194862948615021703947354111 rfl
  have hBridge14 : (rdn q11EdgeS000G013082P07AtanPositive.lo) = N3.frac (1706762474149) 1099511627776 := root129_rdn_cert (1706762474149 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1706762474151 : Int)-1) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) < (68213100610456532422328948633636552266853963227558335082741978551423412968234548624559205711764978204851851425250045833259083137746507915496556375535443620409156416341 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 10197071586777673359790576788773152207217691114990788707653041550801130691494209400232273747417506595262266466287512576278380110195986521090508418346226466087675887615 rfl
  have hInt17 : (68213100610456532422328948633636552266853963227558335082741978551423412968234548624559205711764978204851851425250045833259083137746507915496556375535443620409156416341 : Int) * 1099511627776 ≤ (1706762474151 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 33746416991029786034766937966237215368546559927616594258112810088675391175735897586742472631487179605017234818826162838823324284951994982541316887253773533912324112384 rfl
  have hBridge18 : (rup q11EdgeS000G013082P07AtanPositive.hi) = N3.frac (1706762474151) 1099511627776 := root129_rup_cert (1706762474151 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G013082P07AtanValue.lo = N3.frac (1706762474149) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G013082P07AtanValue.hi = N3.frac (1706762474151) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1706762474149 : Int) * 1099511627776 = (1706762474149 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G013082P07AtanPositive.lo) = q11EdgeS000G013082P07AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1706762474151 : Int) * 1099511627776 = (1706762474151 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G013082P07AtanPositive.hi) = q11EdgeS000G013082P07AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G013082P07 : EV := ⟨⟨((-509467928459 : Rat) / 549755813888), ((-1018935856915 : Rat) / 1099511627776)⟩, ⟨((272580513903 : Rat) / 1099511627776), ((17036282119 : Rat) / 68719476736)⟩, ⟨((1706762474149 : Rat) / 1099511627776), ((1706762474151 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G013082P07AtU_exact : edge q11EdgeS000G013082P07U q11EdgeS000G013082Y = q11EdgeS000G013082P07 := by
  refine q11Edge082_exact q11EdgeS000G013082P07U q11EdgeS000G013082Y q11EdgeS000G013082P07LogArgument q11EdgeS000G013082P07AtanArgument q11EdgeS000G013082P07LogValue q11EdgeS000G013082P07AtanValue q11EdgeS000G013082P07
    q11EdgeS000G013082P07LogArgument_exact q11EdgeS000G013082P07AtanArgument_exact q11EdgeS000G013082P07LogValue_exact q11EdgeS000G013082P07AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G013082P07U = N3.frac (2001973862873868307) (1562667532250730625) := rfl
  have hBridge5 : q11EdgeS000G013082Y = N3.frac (59280886500000) (2500268051601169) := rfl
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
  have hInt17 : 0 < (1562667532250730625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1562667532250730624 rfl
  have hInt18 : (0 : Int) * 1562667532250730625 ≤ (2001973862873868307 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2001973862873868307 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G013082P07U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (2500268051601169 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2500268051601168 rfl
  have hInt22 : (0 : Int) * 2500268051601169 ≤ (59280886500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 59280886500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G013082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G013082P07LogValue.lo = N3.frac (272580513903) (549755813888) := rfl
  have hBridge25 : q11EdgeS000G013082P07LogValue.hi = N3.frac (17036282119) (34359738368) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (272580513903 : Int) * (1099511627776 : Int) = (272580513903 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G013082P07LogValue.lo) = N3.frac (272580513903) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (17036282119 : Int) * (68719476736 : Int) = (17036282119 : Int) * 2 * 34359738368 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G013082P07LogValue.hi) = N3.frac (17036282119) (68719476736) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G013082P07AtanValue.lo = N3.frac (1706762474149) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G013082P07AtanValue.hi = N3.frac (1706762474151) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((272580513903 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-826931113873 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G013082P07LogValue.lo) - (1 : Rat)) = N3.frac (-826931113873) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1562667532250730625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1718171122057705806459043840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (2001973862873868307 : Int) * (-826931113873 : Int) * (1718171122057705806459043840000 : Int) = (-1655494476370920480011822723011 : Int) * 1562667532250730625 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS000G013082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G013082P07LogValue.lo) - (1 : Rat))) = N3.frac (-1655494476370920480011822723011) (1718171122057705806459043840000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (2500268051601169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (5053444476640311195467776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (59280886500000 : Int) * (1706762474149 : Int) * (5053444476640311195467776 : Int) = (185989692118540538765625 : Int) * 2500268051601169 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G013082Y * q11EdgeS000G013082P07AtanValue.lo) = N3.frac (185989692118540538765625) (5053444476640311195467776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1718171122057705806459043840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (5053444476640311195467776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (1718171122057705806459043840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-1655494476370920480011822723011 : Int) * 5053444476640311195467776 + (185989692118540538765625 : Int) * 1718171122057705806459043840000) * (1718171122057705806459043840000 : Int) = (-1592257981050616696831510223011 : Int) * 1718171122057705806459043840000 * 5053444476640311195467776 := rfl
  have hBridge57 : ((q11EdgeS000G013082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G013082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS000G013082Y * q11EdgeS000G013082P07AtanValue.lo)) = N3.frac (-1592257981050616696831510223011) (1718171122057705806459043840000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((17036282119 : Int) * 1 - (1 : Int) * 68719476736) * (68719476736 : Int) = (-51683194617 : Int) * 68719476736 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G013082P07LogValue.hi) - (1 : Rat)) = N3.frac (-51683194617) (68719476736) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1562667532250730625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (107385695128606612903690240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (2001973862873868307 : Int) * (-51683194617 : Int) * (107385695128606612903690240000 : Int) = (-103468404773057406634309303419 : Int) * 1562667532250730625 * 68719476736 := rfl
  have hBridge67 : (q11EdgeS000G013082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G013082P07LogValue.hi) - (1 : Rat))) = N3.frac (-103468404773057406634309303419) (107385695128606612903690240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (2500268051601169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (85908556102885290322952192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (59280886500000 : Int) * (1706762474151 : Int) * (85908556102885290322952192 : Int) = (3161824766018894214421875 : Int) * 2500268051601169 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G013082Y * q11EdgeS000G013082P07AtanValue.hi) = N3.frac (3161824766018894214421875) (85908556102885290322952192) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (107385695128606612903690240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (85908556102885290322952192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (107385695128606612903690240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-103468404773057406634309303419 : Int) * 85908556102885290322952192 + (3161824766018894214421875 : Int) * 107385695128606612903690240000) * (107385695128606612903690240000 : Int) = (-99516123815533788866281959669 : Int) * 107385695128606612903690240000 * 85908556102885290322952192 := rfl
  have hBridge77 : ((q11EdgeS000G013082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G013082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS000G013082Y * q11EdgeS000G013082P07AtanValue.hi)) = N3.frac (-99516123815533788866281959669) (107385695128606612903690240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1718171122057705806459043840000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-1018935856918 : Int) * 1718171122057705806459043840000 ≤ (-1592257981050616696831510223011 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1339110367631987470119903166464 rfl
  have hInt80 : (-1592257981050616696831510223011 : Int) * 1099511627776 < ((-1018935856918 : Int)+1) * 1718171122057705806459043840000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 379060754425718336339140673535 rfl
  have hBridge81 : (rdn ((q11EdgeS000G013082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G013082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS000G013082Y * q11EdgeS000G013082P07AtanValue.lo))) = N3.frac (-1018935856918) 1099511627776 := root129_rdn_cert (-1018935856918 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (107385695128606612903690240000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-1018935856915 : Int)-1) * 107385695128606612903690240000 < (-99516123815533788866281959669 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11589793391534596380327673855 rfl
  have hInt84 : (-99516123815533788866281959669 : Int) * 1099511627776 ≤ (-1018935856915 : Int) * 107385695128606612903690240000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 95795901737072016523362566144 rfl
  have hBridge85 : (rup ((q11EdgeS000G013082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G013082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS000G013082Y * q11EdgeS000G013082P07AtanValue.hi))) = N3.frac (-1018935856915) 1099511627776 := root129_rup_cert (-1018935856915 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G013082P07.g.lo = N3.frac (-509467928459) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-1018935856918 : Int) * 549755813888 = (-509467928459 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G013082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G013082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS000G013082Y * q11EdgeS000G013082P07AtanValue.lo))) = q11EdgeS000G013082P07.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G013082P07.g.hi = N3.frac (-1018935856915) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-1018935856915 : Int) * 1099511627776 = (-1018935856915 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G013082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G013082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS000G013082Y * q11EdgeS000G013082P07AtanValue.hi))) = q11EdgeS000G013082P07.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G013082P07.l.lo = N3.frac (272580513903) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (272580513903 : Int) * 1099511627776 = (272580513903 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G013082P07LogValue.lo) = q11EdgeS000G013082P07.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G013082P07.l.hi = N3.frac (17036282119) (68719476736) := rfl
  have hInt102 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (17036282119 : Int) * 68719476736 = (17036282119 : Int) * 68719476736 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G013082P07LogValue.hi) = q11EdgeS000G013082P07.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G013082P07.a.lo = N3.frac (1706762474149) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1706762474149 : Int) * 1099511627776 = (1706762474149 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G013082P07AtanValue.lo = q11EdgeS000G013082P07.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G013082P07.a.hi = N3.frac (1706762474151) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1706762474151 : Int) * 1099511627776 = (1706762474151 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G013082P07AtanValue.hi = q11EdgeS000G013082P07.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G013082P07_exact : edge (q11EdgeS000G013082X - pinnedEdge 7) q11EdgeS000G013082Y = q11EdgeS000G013082P07 := by
  rw [q11EdgeS000G013082P07U_exact]
  exact q11EdgeS000G013082P07AtU_exact

end Li2Lean.P0.Q11Data
end
