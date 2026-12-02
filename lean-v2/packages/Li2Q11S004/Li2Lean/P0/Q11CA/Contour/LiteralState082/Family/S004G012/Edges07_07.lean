/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G012.Coordinates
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
def q11EdgeS004G012082P07U : Rat := ((712091733672887479187 : Rat) / 694623013117246330625)
def q11EdgeS004G012082P07LogArgument : Rat := ((735268414095353188308423644288635358180969 : Rat) / 482501130352082167897610048295026812890625)
def q11EdgeS004G012082P07AtanArgument : Rat := ((712091733672887479187 : Rat) / 477696322918750000000)
theorem q11EdgeS004G012082P07U_exact : q11EdgeS004G012082X - pinnedEdge 7 = q11EdgeS004G012082P07U := by
  have hBridge1 : q11EdgeS004G012082X = N3.frac (11948340987438316809121) (5556984104937970645000) := rfl
  have hBridge2 : pinnedEdge 7 = N3.frac (36) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5556984104937970645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (694623013117246330625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11948340987438316809121 : Int) * 32 - (36 : Int) * 5556984104937970645000) * (694623013117246330625 : Int) = (712091733672887479187 : Int) * 5556984104937970645000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G012082X - pinnedEdge 7) = N3.frac (712091733672887479187) (694623013117246330625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G012082P07U = N3.frac (712091733672887479187) (694623013117246330625) := rfl
  have hInt9 : (694623013117246330625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (694623013117246330625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (712091733672887479187 : Int) * 694623013117246330625 = (712091733672887479187 : Int) * 694623013117246330625 := rfl
  have hBridge12 : (q11EdgeS004G012082X - pinnedEdge 7) = q11EdgeS004G012082P07U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G012082P07LogArgument_exact : q11EdgeS004G012082P07U ^ 2 + q11EdgeS004G012082Y ^ 2 = q11EdgeS004G012082P07LogArgument := by
  have hBridge1 : q11EdgeS004G012082P07U = N3.frac (712091733672887479187) (694623013117246330625) := rfl
  have hInt2 : (694623013117246330625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (694623013117246330625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (482501130352082167897610048295026812890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (712091733672887479187 : Int) * (712091733672887479187 : Int) * (482501130352082167897610048295026812890625 : Int) = (507074637165258511789322081788635358180969 : Int) * 694623013117246330625 * 694623013117246330625 := rfl
  have hBridge6 : (q11EdgeS004G012082P07U * q11EdgeS004G012082P07U) = N3.frac (507074637165258511789322081788635358180969) (482501130352082167897610048295026812890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G012082P07U ^ 2) = (q11EdgeS004G012082P07U * q11EdgeS004G012082P07U) := pow_two q11EdgeS004G012082P07U
  have hBridge8 : (q11EdgeS004G012082P07U ^ 2) = N3.frac (507074637165258511789322081788635358180969) (482501130352082167897610048295026812890625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G012082Y = N3.frac (764314116670000000) (1111396820987594129) := rfl
  have hInt10 : (1111396820987594129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1111396820987594129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1235202893701330349817881723635268641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (764314116670000000 : Int) * (764314116670000000 : Int) * (1235202893701330349817881723635268641 : Int) = (584176068941042371888900000000000000 : Int) * 1111396820987594129 * 1111396820987594129 := rfl
  have hBridge14 : (q11EdgeS004G012082Y * q11EdgeS004G012082Y) = N3.frac (584176068941042371888900000000000000) (1235202893701330349817881723635268641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G012082Y ^ 2) = (q11EdgeS004G012082Y * q11EdgeS004G012082Y) := pow_two q11EdgeS004G012082Y
  have hBridge16 : (q11EdgeS004G012082Y ^ 2) = N3.frac (584176068941042371888900000000000000) (1235202893701330349817881723635268641) := hBridge15.trans hBridge14
  have hInt17 : (482501130352082167897610048295026812890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1235202893701330349817881723635268641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (482501130352082167897610048295026812890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((507074637165258511789322081788635358180969 : Int) * 1235202893701330349817881723635268641 + (584176068941042371888900000000000000 : Int) * 482501130352082167897610048295026812890625) * (482501130352082167897610048295026812890625 : Int) = (735268414095353188308423644288635358180969 : Int) * 482501130352082167897610048295026812890625 * 1235202893701330349817881723635268641 := rfl
  have hBridge21 : ((q11EdgeS004G012082P07U ^ 2) + (q11EdgeS004G012082Y ^ 2)) = N3.frac (735268414095353188308423644288635358180969) (482501130352082167897610048295026812890625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G012082P07LogArgument = N3.frac (735268414095353188308423644288635358180969) (482501130352082167897610048295026812890625) := rfl
  have hInt23 : (482501130352082167897610048295026812890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (482501130352082167897610048295026812890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (735268414095353188308423644288635358180969 : Int) * 482501130352082167897610048295026812890625 = (735268414095353188308423644288635358180969 : Int) * 482501130352082167897610048295026812890625 := rfl
  have hBridge26 : ((q11EdgeS004G012082P07U ^ 2) + (q11EdgeS004G012082Y ^ 2)) = q11EdgeS004G012082P07LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G012082P07AtanArgument_exact : q11EdgeS004G012082P07U / q11EdgeS004G012082Y = q11EdgeS004G012082P07AtanArgument := by
  have hBridge1 : q11EdgeS004G012082P07U = N3.frac (712091733672887479187) (694623013117246330625) := rfl
  have hBridge2 : q11EdgeS004G012082Y = N3.frac (764314116670000000) (1111396820987594129) := rfl
  have hInt3 : (694623013117246330625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1111396820987594129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (477696322918750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (764314116670000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (712091733672887479187 : Int) * 1111396820987594129 * (477696322918750000000 : Int) = (712091733672887479187 : Int) * 694623013117246330625 * (764314116670000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G012082P07U / q11EdgeS004G012082Y) = N3.frac (712091733672887479187) (477696322918750000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G012082P07AtanArgument = N3.frac (712091733672887479187) (477696322918750000000) := rfl
  have hInt10 : (477696322918750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (477696322918750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (712091733672887479187 : Int) * 477696322918750000000 = (712091733672887479187 : Int) * 477696322918750000000 := rfl
  have hBridge13 : (q11EdgeS004G012082P07U / q11EdgeS004G012082Y) = q11EdgeS004G012082P07AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G012082P07LogK : Int := 1
def q11EdgeS004G012082P07LogDown : Rat := ((418877863687 : Rat) / 549755813888)
def q11EdgeS004G012082P07LogUp : Rat := ((837755727375 : Rat) / 1099511627776)
def q11EdgeS004G012082P07LogY : Rat := ((-130877950201 : Rat) / 968633677575)
theorem q11EdgeS004G012082P07LogK_exact : logRed q11EdgeS004G012082P07LogArgument = q11EdgeS004G012082P07LogK := by
  have hBridge1 : q11EdgeS004G012082P07LogArgument = N3.frac (735268414095353188308423644288635358180969) (482501130352082167897610048295026812890625) := rfl
  have hInt2 : (482501130352082167897610048295026812890625 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (27120286907631012048736555905138188620129 : Int) * 735268414095353188308423644288635358180969 + (-41327758817547344670342214718000296486600 : Int) * 482501130352082167897610048295026812890625 = 1 := rfl
  have hBridge4 : q11EdgeS004G012082P07LogArgument.num = (735268414095353188308423644288635358180969 : Int) ∧ q11EdgeS004G012082P07LogArgument.den = (482501130352082167897610048295026812890625 : Nat) := N3.canonical hInt2 (27120286907631012048736555905138188620129) (-41327758817547344670342214718000296486600) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 139 ≤ 735268414095353188308423644288635358180969 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (735268414095353188308423644288635358180969 : Nat) < 2 ^ (139 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 735268414095353188308423644288635358180969 = 139 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 138 ≤ 482501130352082167897610048295026812890625 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (482501130352082167897610048295026812890625 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 482501130352082167897610048295026812890625 = 138 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (482501130352082167897610048295026812890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (965002260704164335795220096590053625781250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (735268414095353188308423644288635358180969 : Int) * 1 * (965002260704164335795220096590053625781250 : Int) = (735268414095353188308423644288635358180969 : Int) * 482501130352082167897610048295026812890625 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS004G012082P07LogArgument / pow2z (1 : Int)) = N3.frac (735268414095353188308423644288635358180969) (965002260704164335795220096590053625781250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (965002260704164335795220096590053625781250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 965002260704164335795220096590053625781249 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (735268414095353188308423644288635358180969 : Int) * 3 ≤ (4 : Int) * 965002260704164335795220096590053625781250 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1654203800530597778255609453494308428582093 rfl
  have hBridge42 : (q11EdgeS004G012082P07LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (965002260704164335795220096590053625781250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 965002260704164335795220096590053625781249 rfl
  have hInt45 : (2 : Int) * 965002260704164335795220096590053625781250 ≤ (735268414095353188308423644288635358180969 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 275800720877730893334830739685798822980407 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G012082P07LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (139 : Int) - 138 = 1 := rfl
  have he : (Nat.log2 q11EdgeS004G012082P07LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G012082P07LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 735268414095353188308423644288635358180969 : Int) - (Nat.log2 482501130352082167897610048295026812890625 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G012082P07LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS004G012082P07LogDown_exact : rdn (q11EdgeS004G012082P07LogArgument / pow2z q11EdgeS004G012082P07LogK) = q11EdgeS004G012082P07LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G012082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G012082P07LogK]
  have hBridge8 : pow2z q11EdgeS004G012082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G012082P07LogArgument = N3.frac (735268414095353188308423644288635358180969) (482501130352082167897610048295026812890625) := rfl
  have hInt10 : (482501130352082167897610048295026812890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (965002260704164335795220096590053625781250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (735268414095353188308423644288635358180969 : Int) * 1 * (965002260704164335795220096590053625781250 : Int) = (735268414095353188308423644288635358180969 : Int) * 482501130352082167897610048295026812890625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G012082P07LogArgument / pow2z q11EdgeS004G012082P07LogK) = N3.frac (735268414095353188308423644288635358180969) (965002260704164335795220096590053625781250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (965002260704164335795220096590053625781250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (837755727374 : Int) * 965002260704164335795220096590053625781250 ≤ (735268414095353188308423644288635358180969 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 488235989672136333180555891228930814057444 rfl
  have hInt18 : (735268414095353188308423644288635358180969 : Int) * 1099511627776 < ((837755727374 : Int)+1) * 965002260704164335795220096590053625781250 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 476766271032028002614664205361122811723805 rfl
  have hBridge19 : (rdn (q11EdgeS004G012082P07LogArgument / pow2z q11EdgeS004G012082P07LogK)) = N3.frac (837755727374) 1099511627776 := root129_rdn_cert (837755727374 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G012082P07LogDown = N3.frac (418877863687) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (837755727374 : Int) * 549755813888 = (418877863687 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G012082P07LogArgument / pow2z q11EdgeS004G012082P07LogK)) = q11EdgeS004G012082P07LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G012082P07LogUp_exact : rup (q11EdgeS004G012082P07LogArgument / pow2z q11EdgeS004G012082P07LogK) = q11EdgeS004G012082P07LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G012082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G012082P07LogK]
  have hBridge8 : pow2z q11EdgeS004G012082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G012082P07LogArgument = N3.frac (735268414095353188308423644288635358180969) (482501130352082167897610048295026812890625) := rfl
  have hInt10 : (482501130352082167897610048295026812890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (965002260704164335795220096590053625781250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (735268414095353188308423644288635358180969 : Int) * 1 * (965002260704164335795220096590053625781250 : Int) = (735268414095353188308423644288635358180969 : Int) * 482501130352082167897610048295026812890625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G012082P07LogArgument / pow2z q11EdgeS004G012082P07LogK) = N3.frac (735268414095353188308423644288635358180969) (965002260704164335795220096590053625781250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (965002260704164335795220096590053625781250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((837755727375 : Int)-1) * 965002260704164335795220096590053625781250 < (735268414095353188308423644288635358180969 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 488235989672136333180555891228930814057443 rfl
  have hInt18 : (735268414095353188308423644288635358180969 : Int) * 1099511627776 ≤ (837755727375 : Int) * 965002260704164335795220096590053625781250 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 476766271032028002614664205361122811723806 rfl
  have hBridge19 : (rup (q11EdgeS004G012082P07LogArgument / pow2z q11EdgeS004G012082P07LogK)) = N3.frac (837755727375) 1099511627776 := root129_rup_cert (837755727375 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G012082P07LogUp = N3.frac (837755727375) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (837755727375 : Int) * 1099511627776 = (837755727375 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G012082P07LogArgument / pow2z q11EdgeS004G012082P07LogK)) = q11EdgeS004G012082P07LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G012082P07LogY_exact : logCoordinate q11EdgeS004G012082P07LogDown = q11EdgeS004G012082P07LogY := by
  have hBridge1 : q11EdgeS004G012082P07LogDown = N3.frac (418877863687) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((418877863687 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-130877950201 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS004G012082P07LogDown - (1 : Rat)) = N3.frac (-130877950201) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((418877863687 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (968633677575 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS004G012082P07LogDown + (1 : Rat)) = N3.frac (968633677575) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (968633677575 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (968633677575 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-130877950201 : Int) * 549755813888 * (968633677575 : Int) = (-130877950201 : Int) * 549755813888 * (968633677575 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G012082P07LogDown - (1 : Rat)) / (q11EdgeS004G012082P07LogDown + (1 : Rat))) = N3.frac (-130877950201) (968633677575) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G012082P07LogDown = ((q11EdgeS004G012082P07LogDown - (1 : Rat)) / (q11EdgeS004G012082P07LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G012082P07LogDown = N3.frac (-130877950201) (968633677575) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G012082P07LogY = N3.frac (-130877950201) (968633677575) := rfl
  have hInt23 : (968633677575 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (968633677575 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-130877950201 : Int) * 968633677575 = (-130877950201 : Int) * 968633677575 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G012082P07LogDown = q11EdgeS004G012082P07LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G012082P07LogH0 : Rat := ((56331380257565176262797144186579553037100705378845568453188651443683977853932592612210944216532953877282174947105077287132 : Rat) / 55986893516790151516385537967893318397002784910176170848098369350046220922676596086205748016312279186778809833526611328125)
def q11EdgeS004G012082P07LogH1 : Rat := ((20111272087524042485509701509205630148710531747001837505522037238665489390998512515247869827896207 : Rat) / 59671539388683618677876106891924725260872566637949423139564689168564100321388047132628936767578125)
def q11EdgeS004G012082P07LogH2 : Rat := ((12887995222574799523368729901558576335722536482508942988046174730524344032 : Rat) / 63598681572632513936929252079768978372443525396417982188150667659423828125)
def q11EdgeS004G012082P07LogH3 : Rat := ((9823021557508715194798317356555648695105621755607 : Rat) / 67784279393740246784693824748114588984089780078125)
def q11EdgeS004G012082P07LogH4 : Rat := ((1163880506144055395572276 : Rat) / 10320763214657159636686875)
def q11EdgeS004G012082P07LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G012082P07LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G012082P07LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G012082P07LogP1 : Rat := ((17129037848815435940401 : Rat) / 938251201332469057880625)
def q11EdgeS004G012082P07LogP2 : Rat := ((293403937626151737276161338366993663224040801 : Rat) / 880315316801821386814205516209280376416750390625)
def q11EdgeS004G012082P07LogP3 : Rat := ((5025727152589836498189857382499075478531448823255539848114628301201 : Rat) / 825956903540681999180899377659337381460305524628804963482476203369140625)
def q11EdgeS004G012082P07LogP4 : Rat := ((86085870614530739144496783942085155785712104324168575691672025588104153491082406512721601 : Rat) / 774955056995891151660728660934087341050293073220122378435905054137196108069974638086090087890625)
def q11EdgeS004G012082P07LogP5 : Rat := ((1474568136004525562425299238107869630730173137529352729983929925773051830924252117124064826338241953681341302001 : Rat) / 727102513205066902810201791790822316844192011820469751274004796753847024969825923197477246965094534893231296539306640625)
def q11EdgeS004G012082P07LogP6 : Rat := ((25257933412278745712734637291063380125967239036546359463523656579461717999007645981965667700077970671641969174189943162332227178042401 : Rat) / 682204806506511468394945397690521460540304674796698577384807302546551970654114816856296801638846191135330163289234178907344093382358551025390625)
theorem q11EdgeS004G012082P07LogH6_exact : hsum (q11EdgeS004G012082P07LogY ^ 2) 6 0 = q11EdgeS004G012082P07LogH6 := by
  have hBridge1 : q11EdgeS004G012082P07LogY = N3.frac (-130877950201) (968633677575) := rfl
  have hInt2 : (968633677575 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (968633677575 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (938251201332469057880625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-130877950201 : Int) * (-130877950201 : Int) * (938251201332469057880625 : Int) = (17129037848815435940401 : Int) * 968633677575 * 968633677575 := rfl
  have hBridge6 : (q11EdgeS004G012082P07LogY * q11EdgeS004G012082P07LogY) = N3.frac (17129037848815435940401) (938251201332469057880625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G012082P07LogY ^ 2) = (q11EdgeS004G012082P07LogY * q11EdgeS004G012082P07LogY) := pow_two q11EdgeS004G012082P07LogY
  have hBridge8 : (q11EdgeS004G012082P07LogY ^ 2) = N3.frac (17129037848815435940401) (938251201332469057880625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G012082P07LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G012082P07LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G012082P07LogH5_exact : hsum (q11EdgeS004G012082P07LogY ^ 2) 5 1 = q11EdgeS004G012082P07LogH5 := by
  have hBridge1 : q11EdgeS004G012082P07LogY = N3.frac (-130877950201) (968633677575) := rfl
  have hInt2 : (968633677575 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (968633677575 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (938251201332469057880625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-130877950201 : Int) * (-130877950201 : Int) * (938251201332469057880625 : Int) = (17129037848815435940401 : Int) * 968633677575 * 968633677575 := rfl
  have hBridge6 : (q11EdgeS004G012082P07LogY * q11EdgeS004G012082P07LogY) = N3.frac (17129037848815435940401) (938251201332469057880625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G012082P07LogY ^ 2) = (q11EdgeS004G012082P07LogY * q11EdgeS004G012082P07LogY) := pow_two q11EdgeS004G012082P07LogY
  have hBridge8 : (q11EdgeS004G012082P07LogY ^ 2) = N3.frac (17129037848815435940401) (938251201332469057880625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G012082P07LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G012082P07LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (938251201332469057880625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (17129037848815435940401 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 938251201332469057880625 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G012082P07LogY ^ 2) * q11EdgeS004G012082P07LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G012082P07LogY ^ 2) * q11EdgeS004G012082P07LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G012082P07LogY ^ 2) * q11EdgeS004G012082P07LogH6)) = q11EdgeS004G012082P07LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G012082P07LogY ^ 2) 5 0 q11EdgeS004G012082P07LogH6 q11EdgeS004G012082P07LogH5 q11EdgeS004G012082P07LogH6_exact hBridge32
theorem q11EdgeS004G012082P07LogH4_exact : hsum (q11EdgeS004G012082P07LogY ^ 2) 4 2 = q11EdgeS004G012082P07LogH4 := by
  have hBridge1 : q11EdgeS004G012082P07LogY = N3.frac (-130877950201) (968633677575) := rfl
  have hInt2 : (968633677575 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (968633677575 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (938251201332469057880625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-130877950201 : Int) * (-130877950201 : Int) * (938251201332469057880625 : Int) = (17129037848815435940401 : Int) * 968633677575 * 968633677575 := rfl
  have hBridge6 : (q11EdgeS004G012082P07LogY * q11EdgeS004G012082P07LogY) = N3.frac (17129037848815435940401) (938251201332469057880625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G012082P07LogY ^ 2) = (q11EdgeS004G012082P07LogY * q11EdgeS004G012082P07LogY) := pow_two q11EdgeS004G012082P07LogY
  have hBridge8 : (q11EdgeS004G012082P07LogY ^ 2) = N3.frac (17129037848815435940401) (938251201332469057880625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G012082P07LogH4 = N3.frac (1163880506144055395572276) (10320763214657159636686875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G012082P07LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (938251201332469057880625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10320763214657159636686875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (17129037848815435940401 : Int) * (1 : Int) * (10320763214657159636686875 : Int) = (17129037848815435940401 : Int) * 938251201332469057880625 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G012082P07LogY ^ 2) * q11EdgeS004G012082P07LogH5) = N3.frac (17129037848815435940401) (10320763214657159636686875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10320763214657159636686875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (10320763214657159636686875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10320763214657159636686875 + (17129037848815435940401 : Int) * 9) * (10320763214657159636686875 : Int) = (1163880506144055395572276 : Int) * 9 * 10320763214657159636686875 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G012082P07LogY ^ 2) * q11EdgeS004G012082P07LogH5)) = N3.frac (1163880506144055395572276) (10320763214657159636686875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (10320763214657159636686875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (10320763214657159636686875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1163880506144055395572276 : Int) * 10320763214657159636686875 = (1163880506144055395572276 : Int) * 10320763214657159636686875 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G012082P07LogY ^ 2) * q11EdgeS004G012082P07LogH5)) = q11EdgeS004G012082P07LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G012082P07LogY ^ 2) 4 1 q11EdgeS004G012082P07LogH5 q11EdgeS004G012082P07LogH4 q11EdgeS004G012082P07LogH5_exact hBridge32
theorem q11EdgeS004G012082P07LogH3_exact : hsum (q11EdgeS004G012082P07LogY ^ 2) 3 3 = q11EdgeS004G012082P07LogH3 := by
  have hBridge1 : q11EdgeS004G012082P07LogY = N3.frac (-130877950201) (968633677575) := rfl
  have hInt2 : (968633677575 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (968633677575 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (938251201332469057880625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-130877950201 : Int) * (-130877950201 : Int) * (938251201332469057880625 : Int) = (17129037848815435940401 : Int) * 968633677575 * 968633677575 := rfl
  have hBridge6 : (q11EdgeS004G012082P07LogY * q11EdgeS004G012082P07LogY) = N3.frac (17129037848815435940401) (938251201332469057880625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G012082P07LogY ^ 2) = (q11EdgeS004G012082P07LogY * q11EdgeS004G012082P07LogY) := pow_two q11EdgeS004G012082P07LogY
  have hBridge8 : (q11EdgeS004G012082P07LogY ^ 2) = N3.frac (17129037848815435940401) (938251201332469057880625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G012082P07LogH3 = N3.frac (9823021557508715194798317356555648695105621755607) (67784279393740246784693824748114588984089780078125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G012082P07LogH4 = N3.frac (1163880506144055395572276) (10320763214657159636686875) := rfl
  have hInt19 : (938251201332469057880625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (10320763214657159636686875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9683468484820035254956260678302084140584254296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (17129037848815435940401 : Int) * (1163880506144055395572276 : Int) * (9683468484820035254956260678302084140584254296875 : Int) = (19936153241239991406008096893366364931623922676 : Int) * 938251201332469057880625 * 10320763214657159636686875 := rfl
  have hBridge23 : ((q11EdgeS004G012082P07LogY ^ 2) * q11EdgeS004G012082P07LogH4) = N3.frac (19936153241239991406008096893366364931623922676) (9683468484820035254956260678302084140584254296875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9683468484820035254956260678302084140584254296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (67784279393740246784693824748114588984089780078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9683468484820035254956260678302084140584254296875 + (19936153241239991406008096893366364931623922676 : Int) * 7) * (67784279393740246784693824748114588984089780078125 : Int) = (9823021557508715194798317356555648695105621755607 : Int) * 7 * 9683468484820035254956260678302084140584254296875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G012082P07LogY ^ 2) * q11EdgeS004G012082P07LogH4)) = N3.frac (9823021557508715194798317356555648695105621755607) (67784279393740246784693824748114588984089780078125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (67784279393740246784693824748114588984089780078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (67784279393740246784693824748114588984089780078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (9823021557508715194798317356555648695105621755607 : Int) * 67784279393740246784693824748114588984089780078125 = (9823021557508715194798317356555648695105621755607 : Int) * 67784279393740246784693824748114588984089780078125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G012082P07LogY ^ 2) * q11EdgeS004G012082P07LogH4)) = q11EdgeS004G012082P07LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G012082P07LogY ^ 2) 3 2 q11EdgeS004G012082P07LogH4 q11EdgeS004G012082P07LogH3 q11EdgeS004G012082P07LogH4_exact hBridge32
theorem q11EdgeS004G012082P07LogH2_exact : hsum (q11EdgeS004G012082P07LogY ^ 2) 2 4 = q11EdgeS004G012082P07LogH2 := by
  have hBridge1 : q11EdgeS004G012082P07LogY = N3.frac (-130877950201) (968633677575) := rfl
  have hInt2 : (968633677575 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (968633677575 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (938251201332469057880625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-130877950201 : Int) * (-130877950201 : Int) * (938251201332469057880625 : Int) = (17129037848815435940401 : Int) * 968633677575 * 968633677575 := rfl
  have hBridge6 : (q11EdgeS004G012082P07LogY * q11EdgeS004G012082P07LogY) = N3.frac (17129037848815435940401) (938251201332469057880625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G012082P07LogY ^ 2) = (q11EdgeS004G012082P07LogY * q11EdgeS004G012082P07LogY) := pow_two q11EdgeS004G012082P07LogY
  have hBridge8 : (q11EdgeS004G012082P07LogY ^ 2) = N3.frac (17129037848815435940401) (938251201332469057880625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G012082P07LogH2 = N3.frac (12887995222574799523368729901558576335722536482508942988046174730524344032) (63598681572632513936929252079768978372443525396417982188150667659423828125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G012082P07LogH3 = N3.frac (9823021557508715194798317356555648695105621755607) (67784279393740246784693824748114588984089780078125) := rfl
  have hInt19 : (938251201332469057880625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (67784279393740246784693824748114588984089780078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (63598681572632513936929252079768978372443525396417982188150667659423828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (17129037848815435940401 : Int) * (9823021557508715194798317356555648695105621755607 : Int) * (63598681572632513936929252079768978372443525396417982188150667659423828125 : Int) = (168258908048296735982879485604780661233831403225346550416041198639578407 : Int) * 938251201332469057880625 * 67784279393740246784693824748114588984089780078125 := rfl
  have hBridge23 : ((q11EdgeS004G012082P07LogY ^ 2) * q11EdgeS004G012082P07LogH3) = N3.frac (168258908048296735982879485604780661233831403225346550416041198639578407) (63598681572632513936929252079768978372443525396417982188150667659423828125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (63598681572632513936929252079768978372443525396417982188150667659423828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (63598681572632513936929252079768978372443525396417982188150667659423828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 63598681572632513936929252079768978372443525396417982188150667659423828125 + (168258908048296735982879485604780661233831403225346550416041198639578407 : Int) * 5) * (63598681572632513936929252079768978372443525396417982188150667659423828125 : Int) = (12887995222574799523368729901558576335722536482508942988046174730524344032 : Int) * 5 * 63598681572632513936929252079768978372443525396417982188150667659423828125 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G012082P07LogY ^ 2) * q11EdgeS004G012082P07LogH3)) = N3.frac (12887995222574799523368729901558576335722536482508942988046174730524344032) (63598681572632513936929252079768978372443525396417982188150667659423828125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (63598681572632513936929252079768978372443525396417982188150667659423828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (63598681572632513936929252079768978372443525396417982188150667659423828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (12887995222574799523368729901558576335722536482508942988046174730524344032 : Int) * 63598681572632513936929252079768978372443525396417982188150667659423828125 = (12887995222574799523368729901558576335722536482508942988046174730524344032 : Int) * 63598681572632513936929252079768978372443525396417982188150667659423828125 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G012082P07LogY ^ 2) * q11EdgeS004G012082P07LogH3)) = q11EdgeS004G012082P07LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G012082P07LogY ^ 2) 2 3 q11EdgeS004G012082P07LogH3 q11EdgeS004G012082P07LogH2 q11EdgeS004G012082P07LogH3_exact hBridge32
theorem q11EdgeS004G012082P07LogH1_exact : hsum (q11EdgeS004G012082P07LogY ^ 2) 1 5 = q11EdgeS004G012082P07LogH1 := by
  have hBridge1 : q11EdgeS004G012082P07LogY = N3.frac (-130877950201) (968633677575) := rfl
  have hInt2 : (968633677575 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (968633677575 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (938251201332469057880625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-130877950201 : Int) * (-130877950201 : Int) * (938251201332469057880625 : Int) = (17129037848815435940401 : Int) * 968633677575 * 968633677575 := rfl
  have hBridge6 : (q11EdgeS004G012082P07LogY * q11EdgeS004G012082P07LogY) = N3.frac (17129037848815435940401) (938251201332469057880625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G012082P07LogY ^ 2) = (q11EdgeS004G012082P07LogY * q11EdgeS004G012082P07LogY) := pow_two q11EdgeS004G012082P07LogY
  have hBridge8 : (q11EdgeS004G012082P07LogY ^ 2) = N3.frac (17129037848815435940401) (938251201332469057880625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G012082P07LogH1 = N3.frac (20111272087524042485509701509205630148710531747001837505522037238665489390998512515247869827896207) (59671539388683618677876106891924725260872566637949423139564689168564100321388047132628936767578125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G012082P07LogH2 = N3.frac (12887995222574799523368729901558576335722536482508942988046174730524344032) (63598681572632513936929252079768978372443525396417982188150667659423828125) := rfl
  have hInt19 : (938251201332469057880625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (63598681572632513936929252079768978372443525396417982188150667659423828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (59671539388683618677876106891924725260872566637949423139564689168564100321388047132628936767578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (17129037848815435940401 : Int) * (12887995222574799523368729901558576335722536482508942988046174730524344032 : Int) * (59671539388683618677876106891924725260872566637949423139564689168564100321388047132628936767578125 : Int) = (220758957962836259550999211897388395086342867685363125667140849144122617202496804371557572036832 : Int) * 938251201332469057880625 * 63598681572632513936929252079768978372443525396417982188150667659423828125 := rfl
  have hBridge23 : ((q11EdgeS004G012082P07LogY ^ 2) * q11EdgeS004G012082P07LogH2) = N3.frac (220758957962836259550999211897388395086342867685363125667140849144122617202496804371557572036832) (59671539388683618677876106891924725260872566637949423139564689168564100321388047132628936767578125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (59671539388683618677876106891924725260872566637949423139564689168564100321388047132628936767578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (59671539388683618677876106891924725260872566637949423139564689168564100321388047132628936767578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 59671539388683618677876106891924725260872566637949423139564689168564100321388047132628936767578125 + (220758957962836259550999211897388395086342867685363125667140849144122617202496804371557572036832 : Int) * 3) * (59671539388683618677876106891924725260872566637949423139564689168564100321388047132628936767578125 : Int) = (20111272087524042485509701509205630148710531747001837505522037238665489390998512515247869827896207 : Int) * 3 * 59671539388683618677876106891924725260872566637949423139564689168564100321388047132628936767578125 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G012082P07LogY ^ 2) * q11EdgeS004G012082P07LogH2)) = N3.frac (20111272087524042485509701509205630148710531747001837505522037238665489390998512515247869827896207) (59671539388683618677876106891924725260872566637949423139564689168564100321388047132628936767578125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (59671539388683618677876106891924725260872566637949423139564689168564100321388047132628936767578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (59671539388683618677876106891924725260872566637949423139564689168564100321388047132628936767578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (20111272087524042485509701509205630148710531747001837505522037238665489390998512515247869827896207 : Int) * 59671539388683618677876106891924725260872566637949423139564689168564100321388047132628936767578125 = (20111272087524042485509701509205630148710531747001837505522037238665489390998512515247869827896207 : Int) * 59671539388683618677876106891924725260872566637949423139564689168564100321388047132628936767578125 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G012082P07LogY ^ 2) * q11EdgeS004G012082P07LogH2)) = q11EdgeS004G012082P07LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G012082P07LogY ^ 2) 1 4 q11EdgeS004G012082P07LogH2 q11EdgeS004G012082P07LogH1 q11EdgeS004G012082P07LogH2_exact hBridge32
theorem q11EdgeS004G012082P07LogH0_exact : hsum (q11EdgeS004G012082P07LogY ^ 2) 0 6 = q11EdgeS004G012082P07LogH0 := by
  have hBridge1 : q11EdgeS004G012082P07LogY = N3.frac (-130877950201) (968633677575) := rfl
  have hInt2 : (968633677575 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (968633677575 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (938251201332469057880625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-130877950201 : Int) * (-130877950201 : Int) * (938251201332469057880625 : Int) = (17129037848815435940401 : Int) * 968633677575 * 968633677575 := rfl
  have hBridge6 : (q11EdgeS004G012082P07LogY * q11EdgeS004G012082P07LogY) = N3.frac (17129037848815435940401) (938251201332469057880625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G012082P07LogY ^ 2) = (q11EdgeS004G012082P07LogY * q11EdgeS004G012082P07LogY) := pow_two q11EdgeS004G012082P07LogY
  have hBridge8 : (q11EdgeS004G012082P07LogY ^ 2) = N3.frac (17129037848815435940401) (938251201332469057880625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G012082P07LogH0 = N3.frac (56331380257565176262797144186579553037100705378845568453188651443683977853932592612210944216532953877282174947105077287132) (55986893516790151516385537967893318397002784910176170848098369350046220922676596086205748016312279186778809833526611328125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G012082P07LogH1 = N3.frac (20111272087524042485509701509205630148710531747001837505522037238665489390998512515247869827896207) (59671539388683618677876106891924725260872566637949423139564689168564100321388047132628936767578125) := rfl
  have hInt19 : (938251201332469057880625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (59671539388683618677876106891924725260872566637949423139564689168564100321388047132628936767578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (55986893516790151516385537967893318397002784910176170848098369350046220922676596086205748016312279186778809833526611328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (17129037848815435940401 : Int) * (20111272087524042485509701509205630148710531747001837505522037238665489390998512515247869827896207 : Int) * (55986893516790151516385537967893318397002784910176170848098369350046220922676596086205748016312279186778809833526611328125 : Int) = (344486740775024746411606218686234640097920468669397605090282093637756931255996526005196200220674690503365113578465959007 : Int) * 938251201332469057880625 * 59671539388683618677876106891924725260872566637949423139564689168564100321388047132628936767578125 := rfl
  have hBridge23 : ((q11EdgeS004G012082P07LogY ^ 2) * q11EdgeS004G012082P07LogH1) = N3.frac (344486740775024746411606218686234640097920468669397605090282093637756931255996526005196200220674690503365113578465959007) (55986893516790151516385537967893318397002784910176170848098369350046220922676596086205748016312279186778809833526611328125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (55986893516790151516385537967893318397002784910176170848098369350046220922676596086205748016312279186778809833526611328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (55986893516790151516385537967893318397002784910176170848098369350046220922676596086205748016312279186778809833526611328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 55986893516790151516385537967893318397002784910176170848098369350046220922676596086205748016312279186778809833526611328125 + (344486740775024746411606218686234640097920468669397605090282093637756931255996526005196200220674690503365113578465959007 : Int) * 1) * (55986893516790151516385537967893318397002784910176170848098369350046220922676596086205748016312279186778809833526611328125 : Int) = (56331380257565176262797144186579553037100705378845568453188651443683977853932592612210944216532953877282174947105077287132 : Int) * 1 * 55986893516790151516385537967893318397002784910176170848098369350046220922676596086205748016312279186778809833526611328125 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G012082P07LogY ^ 2) * q11EdgeS004G012082P07LogH1)) = N3.frac (56331380257565176262797144186579553037100705378845568453188651443683977853932592612210944216532953877282174947105077287132) (55986893516790151516385537967893318397002784910176170848098369350046220922676596086205748016312279186778809833526611328125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (55986893516790151516385537967893318397002784910176170848098369350046220922676596086205748016312279186778809833526611328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (55986893516790151516385537967893318397002784910176170848098369350046220922676596086205748016312279186778809833526611328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (56331380257565176262797144186579553037100705378845568453188651443683977853932592612210944216532953877282174947105077287132 : Int) * 55986893516790151516385537967893318397002784910176170848098369350046220922676596086205748016312279186778809833526611328125 = (56331380257565176262797144186579553037100705378845568453188651443683977853932592612210944216532953877282174947105077287132 : Int) * 55986893516790151516385537967893318397002784910176170848098369350046220922676596086205748016312279186778809833526611328125 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G012082P07LogY ^ 2) * q11EdgeS004G012082P07LogH1)) = q11EdgeS004G012082P07LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G012082P07LogY ^ 2) 0 5 q11EdgeS004G012082P07LogH1 q11EdgeS004G012082P07LogH0 q11EdgeS004G012082P07LogH1_exact hBridge32
theorem q11EdgeS004G012082P07LogP0_exact : (q11EdgeS004G012082P07LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G012082P07LogP0 := by
  have hBridge1 : q11EdgeS004G012082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G012082P07LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G012082P07LogP1_exact : (q11EdgeS004G012082P07LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G012082P07LogP1 := by
  have hBridge1 : q11EdgeS004G012082P07LogP1 = N3.frac (17129037848815435940401) (938251201332469057880625) := rfl
  have hBridge2 : q11EdgeS004G012082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G012082P07LogY = N3.frac (-130877950201) (968633677575) := rfl
  have hInt4 : (968633677575 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (968633677575 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (938251201332469057880625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-130877950201 : Int) * (-130877950201 : Int) * (938251201332469057880625 : Int) = (17129037848815435940401 : Int) * 968633677575 * 968633677575 := rfl
  have hBridge8 : (q11EdgeS004G012082P07LogY * q11EdgeS004G012082P07LogY) = N3.frac (17129037848815435940401) (938251201332469057880625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G012082P07LogY ^ 2) = (q11EdgeS004G012082P07LogY * q11EdgeS004G012082P07LogY) := pow_two q11EdgeS004G012082P07LogY
  have hBridge10 : (q11EdgeS004G012082P07LogY ^ 2) = N3.frac (17129037848815435940401) (938251201332469057880625) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (938251201332469057880625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (938251201332469057880625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (17129037848815435940401 : Int) * (938251201332469057880625 : Int) = (17129037848815435940401 : Int) * 1 * 938251201332469057880625 := rfl
  have hBridge15 : (q11EdgeS004G012082P07LogP0 * (q11EdgeS004G012082P07LogY ^ 2)) = N3.frac (17129037848815435940401) (938251201332469057880625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (938251201332469057880625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (938251201332469057880625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (17129037848815435940401 : Int) * 938251201332469057880625 = (17129037848815435940401 : Int) * 938251201332469057880625 := rfl
  have hBridge19 : (q11EdgeS004G012082P07LogP0 * (q11EdgeS004G012082P07LogY ^ 2)) = q11EdgeS004G012082P07LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G012082P07LogY ^ 2) 0 q11EdgeS004G012082P07LogP0 q11EdgeS004G012082P07LogP1 q11EdgeS004G012082P07LogP0_exact hBridge19
theorem q11EdgeS004G012082P07LogP2_exact : (q11EdgeS004G012082P07LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G012082P07LogP2 := by
  have hBridge1 : q11EdgeS004G012082P07LogP2 = N3.frac (293403937626151737276161338366993663224040801) (880315316801821386814205516209280376416750390625) := rfl
  have hBridge2 : q11EdgeS004G012082P07LogP1 = N3.frac (17129037848815435940401) (938251201332469057880625) := rfl
  have hBridge3 : q11EdgeS004G012082P07LogY = N3.frac (-130877950201) (968633677575) := rfl
  have hInt4 : (968633677575 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (968633677575 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (938251201332469057880625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-130877950201 : Int) * (-130877950201 : Int) * (938251201332469057880625 : Int) = (17129037848815435940401 : Int) * 968633677575 * 968633677575 := rfl
  have hBridge8 : (q11EdgeS004G012082P07LogY * q11EdgeS004G012082P07LogY) = N3.frac (17129037848815435940401) (938251201332469057880625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G012082P07LogY ^ 2) = (q11EdgeS004G012082P07LogY * q11EdgeS004G012082P07LogY) := pow_two q11EdgeS004G012082P07LogY
  have hBridge10 : (q11EdgeS004G012082P07LogY ^ 2) = N3.frac (17129037848815435940401) (938251201332469057880625) := hBridge9.trans hBridge8
  have hInt11 : (938251201332469057880625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (938251201332469057880625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (880315316801821386814205516209280376416750390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (17129037848815435940401 : Int) * (17129037848815435940401 : Int) * (880315316801821386814205516209280376416750390625 : Int) = (293403937626151737276161338366993663224040801 : Int) * 938251201332469057880625 * 938251201332469057880625 := rfl
  have hBridge15 : (q11EdgeS004G012082P07LogP1 * (q11EdgeS004G012082P07LogY ^ 2)) = N3.frac (293403937626151737276161338366993663224040801) (880315316801821386814205516209280376416750390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (880315316801821386814205516209280376416750390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (880315316801821386814205516209280376416750390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (293403937626151737276161338366993663224040801 : Int) * 880315316801821386814205516209280376416750390625 = (293403937626151737276161338366993663224040801 : Int) * 880315316801821386814205516209280376416750390625 := rfl
  have hBridge19 : (q11EdgeS004G012082P07LogP1 * (q11EdgeS004G012082P07LogY ^ 2)) = q11EdgeS004G012082P07LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G012082P07LogY ^ 2) 1 q11EdgeS004G012082P07LogP1 q11EdgeS004G012082P07LogP2 q11EdgeS004G012082P07LogP1_exact hBridge19
theorem q11EdgeS004G012082P07LogP3_exact : (q11EdgeS004G012082P07LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G012082P07LogP3 := by
  have hBridge1 : q11EdgeS004G012082P07LogP3 = N3.frac (5025727152589836498189857382499075478531448823255539848114628301201) (825956903540681999180899377659337381460305524628804963482476203369140625) := rfl
  have hBridge2 : q11EdgeS004G012082P07LogP2 = N3.frac (293403937626151737276161338366993663224040801) (880315316801821386814205516209280376416750390625) := rfl
  have hBridge3 : q11EdgeS004G012082P07LogY = N3.frac (-130877950201) (968633677575) := rfl
  have hInt4 : (968633677575 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (968633677575 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (938251201332469057880625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-130877950201 : Int) * (-130877950201 : Int) * (938251201332469057880625 : Int) = (17129037848815435940401 : Int) * 968633677575 * 968633677575 := rfl
  have hBridge8 : (q11EdgeS004G012082P07LogY * q11EdgeS004G012082P07LogY) = N3.frac (17129037848815435940401) (938251201332469057880625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G012082P07LogY ^ 2) = (q11EdgeS004G012082P07LogY * q11EdgeS004G012082P07LogY) := pow_two q11EdgeS004G012082P07LogY
  have hBridge10 : (q11EdgeS004G012082P07LogY ^ 2) = N3.frac (17129037848815435940401) (938251201332469057880625) := hBridge9.trans hBridge8
  have hInt11 : (880315316801821386814205516209280376416750390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (938251201332469057880625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (825956903540681999180899377659337381460305524628804963482476203369140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (293403937626151737276161338366993663224040801 : Int) * (17129037848815435940401 : Int) * (825956903540681999180899377659337381460305524628804963482476203369140625 : Int) = (5025727152589836498189857382499075478531448823255539848114628301201 : Int) * 880315316801821386814205516209280376416750390625 * 938251201332469057880625 := rfl
  have hBridge15 : (q11EdgeS004G012082P07LogP2 * (q11EdgeS004G012082P07LogY ^ 2)) = N3.frac (5025727152589836498189857382499075478531448823255539848114628301201) (825956903540681999180899377659337381460305524628804963482476203369140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (825956903540681999180899377659337381460305524628804963482476203369140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (825956903540681999180899377659337381460305524628804963482476203369140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5025727152589836498189857382499075478531448823255539848114628301201 : Int) * 825956903540681999180899377659337381460305524628804963482476203369140625 = (5025727152589836498189857382499075478531448823255539848114628301201 : Int) * 825956903540681999180899377659337381460305524628804963482476203369140625 := rfl
  have hBridge19 : (q11EdgeS004G012082P07LogP2 * (q11EdgeS004G012082P07LogY ^ 2)) = q11EdgeS004G012082P07LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G012082P07LogY ^ 2) 2 q11EdgeS004G012082P07LogP2 q11EdgeS004G012082P07LogP3 q11EdgeS004G012082P07LogP2_exact hBridge19
theorem q11EdgeS004G012082P07LogP4_exact : (q11EdgeS004G012082P07LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G012082P07LogP4 := by
  have hBridge1 : q11EdgeS004G012082P07LogP4 = N3.frac (86085870614530739144496783942085155785712104324168575691672025588104153491082406512721601) (774955056995891151660728660934087341050293073220122378435905054137196108069974638086090087890625) := rfl
  have hBridge2 : q11EdgeS004G012082P07LogP3 = N3.frac (5025727152589836498189857382499075478531448823255539848114628301201) (825956903540681999180899377659337381460305524628804963482476203369140625) := rfl
  have hBridge3 : q11EdgeS004G012082P07LogY = N3.frac (-130877950201) (968633677575) := rfl
  have hInt4 : (968633677575 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (968633677575 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (938251201332469057880625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-130877950201 : Int) * (-130877950201 : Int) * (938251201332469057880625 : Int) = (17129037848815435940401 : Int) * 968633677575 * 968633677575 := rfl
  have hBridge8 : (q11EdgeS004G012082P07LogY * q11EdgeS004G012082P07LogY) = N3.frac (17129037848815435940401) (938251201332469057880625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G012082P07LogY ^ 2) = (q11EdgeS004G012082P07LogY * q11EdgeS004G012082P07LogY) := pow_two q11EdgeS004G012082P07LogY
  have hBridge10 : (q11EdgeS004G012082P07LogY ^ 2) = N3.frac (17129037848815435940401) (938251201332469057880625) := hBridge9.trans hBridge8
  have hInt11 : (825956903540681999180899377659337381460305524628804963482476203369140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (938251201332469057880625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (774955056995891151660728660934087341050293073220122378435905054137196108069974638086090087890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5025727152589836498189857382499075478531448823255539848114628301201 : Int) * (17129037848815435940401 : Int) * (774955056995891151660728660934087341050293073220122378435905054137196108069974638086090087890625 : Int) = (86085870614530739144496783942085155785712104324168575691672025588104153491082406512721601 : Int) * 825956903540681999180899377659337381460305524628804963482476203369140625 * 938251201332469057880625 := rfl
  have hBridge15 : (q11EdgeS004G012082P07LogP3 * (q11EdgeS004G012082P07LogY ^ 2)) = N3.frac (86085870614530739144496783942085155785712104324168575691672025588104153491082406512721601) (774955056995891151660728660934087341050293073220122378435905054137196108069974638086090087890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (774955056995891151660728660934087341050293073220122378435905054137196108069974638086090087890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (774955056995891151660728660934087341050293073220122378435905054137196108069974638086090087890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (86085870614530739144496783942085155785712104324168575691672025588104153491082406512721601 : Int) * 774955056995891151660728660934087341050293073220122378435905054137196108069974638086090087890625 = (86085870614530739144496783942085155785712104324168575691672025588104153491082406512721601 : Int) * 774955056995891151660728660934087341050293073220122378435905054137196108069974638086090087890625 := rfl
  have hBridge19 : (q11EdgeS004G012082P07LogP3 * (q11EdgeS004G012082P07LogY ^ 2)) = q11EdgeS004G012082P07LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G012082P07LogY ^ 2) 3 q11EdgeS004G012082P07LogP3 q11EdgeS004G012082P07LogP4 q11EdgeS004G012082P07LogP3_exact hBridge19
theorem q11EdgeS004G012082P07LogP5_exact : (q11EdgeS004G012082P07LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G012082P07LogP5 := by
  have hBridge1 : q11EdgeS004G012082P07LogP5 = N3.frac (1474568136004525562425299238107869630730173137529352729983929925773051830924252117124064826338241953681341302001) (727102513205066902810201791790822316844192011820469751274004796753847024969825923197477246965094534893231296539306640625) := rfl
  have hBridge2 : q11EdgeS004G012082P07LogP4 = N3.frac (86085870614530739144496783942085155785712104324168575691672025588104153491082406512721601) (774955056995891151660728660934087341050293073220122378435905054137196108069974638086090087890625) := rfl
  have hBridge3 : q11EdgeS004G012082P07LogY = N3.frac (-130877950201) (968633677575) := rfl
  have hInt4 : (968633677575 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (968633677575 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (938251201332469057880625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-130877950201 : Int) * (-130877950201 : Int) * (938251201332469057880625 : Int) = (17129037848815435940401 : Int) * 968633677575 * 968633677575 := rfl
  have hBridge8 : (q11EdgeS004G012082P07LogY * q11EdgeS004G012082P07LogY) = N3.frac (17129037848815435940401) (938251201332469057880625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G012082P07LogY ^ 2) = (q11EdgeS004G012082P07LogY * q11EdgeS004G012082P07LogY) := pow_two q11EdgeS004G012082P07LogY
  have hBridge10 : (q11EdgeS004G012082P07LogY ^ 2) = N3.frac (17129037848815435940401) (938251201332469057880625) := hBridge9.trans hBridge8
  have hInt11 : (774955056995891151660728660934087341050293073220122378435905054137196108069974638086090087890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (938251201332469057880625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (727102513205066902810201791790822316844192011820469751274004796753847024969825923197477246965094534893231296539306640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (86085870614530739144496783942085155785712104324168575691672025588104153491082406512721601 : Int) * (17129037848815435940401 : Int) * (727102513205066902810201791790822316844192011820469751274004796753847024969825923197477246965094534893231296539306640625 : Int) = (1474568136004525562425299238107869630730173137529352729983929925773051830924252117124064826338241953681341302001 : Int) * 774955056995891151660728660934087341050293073220122378435905054137196108069974638086090087890625 * 938251201332469057880625 := rfl
  have hBridge15 : (q11EdgeS004G012082P07LogP4 * (q11EdgeS004G012082P07LogY ^ 2)) = N3.frac (1474568136004525562425299238107869630730173137529352729983929925773051830924252117124064826338241953681341302001) (727102513205066902810201791790822316844192011820469751274004796753847024969825923197477246965094534893231296539306640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (727102513205066902810201791790822316844192011820469751274004796753847024969825923197477246965094534893231296539306640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (727102513205066902810201791790822316844192011820469751274004796753847024969825923197477246965094534893231296539306640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1474568136004525562425299238107869630730173137529352729983929925773051830924252117124064826338241953681341302001 : Int) * 727102513205066902810201791790822316844192011820469751274004796753847024969825923197477246965094534893231296539306640625 = (1474568136004525562425299238107869630730173137529352729983929925773051830924252117124064826338241953681341302001 : Int) * 727102513205066902810201791790822316844192011820469751274004796753847024969825923197477246965094534893231296539306640625 := rfl
  have hBridge19 : (q11EdgeS004G012082P07LogP4 * (q11EdgeS004G012082P07LogY ^ 2)) = q11EdgeS004G012082P07LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G012082P07LogY ^ 2) 4 q11EdgeS004G012082P07LogP4 q11EdgeS004G012082P07LogP5 q11EdgeS004G012082P07LogP4_exact hBridge19
theorem q11EdgeS004G012082P07LogP6_exact : (q11EdgeS004G012082P07LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G012082P07LogP6 := by
  have hBridge1 : q11EdgeS004G012082P07LogP6 = N3.frac (25257933412278745712734637291063380125967239036546359463523656579461717999007645981965667700077970671641969174189943162332227178042401) (682204806506511468394945397690521460540304674796698577384807302546551970654114816856296801638846191135330163289234178907344093382358551025390625) := rfl
  have hBridge2 : q11EdgeS004G012082P07LogP5 = N3.frac (1474568136004525562425299238107869630730173137529352729983929925773051830924252117124064826338241953681341302001) (727102513205066902810201791790822316844192011820469751274004796753847024969825923197477246965094534893231296539306640625) := rfl
  have hBridge3 : q11EdgeS004G012082P07LogY = N3.frac (-130877950201) (968633677575) := rfl
  have hInt4 : (968633677575 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (968633677575 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (938251201332469057880625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-130877950201 : Int) * (-130877950201 : Int) * (938251201332469057880625 : Int) = (17129037848815435940401 : Int) * 968633677575 * 968633677575 := rfl
  have hBridge8 : (q11EdgeS004G012082P07LogY * q11EdgeS004G012082P07LogY) = N3.frac (17129037848815435940401) (938251201332469057880625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G012082P07LogY ^ 2) = (q11EdgeS004G012082P07LogY * q11EdgeS004G012082P07LogY) := pow_two q11EdgeS004G012082P07LogY
  have hBridge10 : (q11EdgeS004G012082P07LogY ^ 2) = N3.frac (17129037848815435940401) (938251201332469057880625) := hBridge9.trans hBridge8
  have hInt11 : (727102513205066902810201791790822316844192011820469751274004796753847024969825923197477246965094534893231296539306640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (938251201332469057880625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (682204806506511468394945397690521460540304674796698577384807302546551970654114816856296801638846191135330163289234178907344093382358551025390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1474568136004525562425299238107869630730173137529352729983929925773051830924252117124064826338241953681341302001 : Int) * (17129037848815435940401 : Int) * (682204806506511468394945397690521460540304674796698577384807302546551970654114816856296801638846191135330163289234178907344093382358551025390625 : Int) = (25257933412278745712734637291063380125967239036546359463523656579461717999007645981965667700077970671641969174189943162332227178042401 : Int) * 727102513205066902810201791790822316844192011820469751274004796753847024969825923197477246965094534893231296539306640625 * 938251201332469057880625 := rfl
  have hBridge15 : (q11EdgeS004G012082P07LogP5 * (q11EdgeS004G012082P07LogY ^ 2)) = N3.frac (25257933412278745712734637291063380125967239036546359463523656579461717999007645981965667700077970671641969174189943162332227178042401) (682204806506511468394945397690521460540304674796698577384807302546551970654114816856296801638846191135330163289234178907344093382358551025390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (682204806506511468394945397690521460540304674796698577384807302546551970654114816856296801638846191135330163289234178907344093382358551025390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (682204806506511468394945397690521460540304674796698577384807302546551970654114816856296801638846191135330163289234178907344093382358551025390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (25257933412278745712734637291063380125967239036546359463523656579461717999007645981965667700077970671641969174189943162332227178042401 : Int) * 682204806506511468394945397690521460540304674796698577384807302546551970654114816856296801638846191135330163289234178907344093382358551025390625 = (25257933412278745712734637291063380125967239036546359463523656579461717999007645981965667700077970671641969174189943162332227178042401 : Int) * 682204806506511468394945397690521460540304674796698577384807302546551970654114816856296801638846191135330163289234178907344093382358551025390625 := rfl
  have hBridge19 : (q11EdgeS004G012082P07LogP5 * (q11EdgeS004G012082P07LogY ^ 2)) = q11EdgeS004G012082P07LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G012082P07LogY ^ 2) 5 q11EdgeS004G012082P07LogP5 q11EdgeS004G012082P07LogP6 q11EdgeS004G012082P07LogP5_exact hBridge19
def q11EdgeS004G012082P07LogPositive : QI := ⟨((463171866187 : Rat) / 1099511627776), ((115792966553 : Rat) / 274877906944)⟩
theorem q11EdgeS004G012082P07LogPositive_exact : logPos q11EdgeS004G012082P07LogArgument q11EdgeS004G012082P07LogK = q11EdgeS004G012082P07LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G012082P07LogArgument q11EdgeS004G012082P07LogK q11EdgeS004G012082P07LogDown q11EdgeS004G012082P07LogUp q11EdgeS004G012082P07LogY q11EdgeS004G012082P07LogH0 q11EdgeS004G012082P07LogP6 q11EdgeS004G012082P07LogPositive
    q11EdgeS004G012082P07LogDown_exact q11EdgeS004G012082P07LogUp_exact q11EdgeS004G012082P07LogY_exact q11EdgeS004G012082P07LogH0_exact q11EdgeS004G012082P07LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G012082P07LogDown = N3.frac (418877863687) (549755813888) := rfl
  have hBridge5 : q11EdgeS004G012082P07LogUp = N3.frac (837755727375) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G012082P07LogY = N3.frac (-130877950201) (968633677575) := rfl
  have hBridge7 : q11EdgeS004G012082P07LogH0 = N3.frac (56331380257565176262797144186579553037100705378845568453188651443683977853932592612210944216532953877282174947105077287132) (55986893516790151516385537967893318397002784910176170848098369350046220922676596086205748016312279186778809833526611328125) := rfl
  have hBridge8 : q11EdgeS004G012082P07LogP6 = N3.frac (25257933412278745712734637291063380125967239036546359463523656579461717999007645981965667700077970671641969174189943162332227178042401) (682204806506511468394945397690521460540304674796698577384807302546551970654114816856296801638846191135330163289234178907344093382358551025390625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (418877863687 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 418877863686 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G012082P07LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (968633677575 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 968633677574 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-130877950201 : Int) * 1 < (0 : Int) * 968633677575 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 130877950200 rfl
  have hBridge16 : q11EdgeS004G012082P07LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G012082P07LogY) = N3.frac (130877950201) (968633677575) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-130877950201) (968633677575))
  have hInt18 : (968633677575 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (55986893516790151516385537967893318397002784910176170848098369350046220922676596086205748016312279186778809833526611328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (54230790563168369472857986513385297274159211405060660409725030198895933468563140979364325429144324078319688887130455062389373779296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-130877950201 : Int) * (56331380257565176262797144186579553037100705378845568453188651443683977853932592612210944216532953877282174947105077287132 : Int) * (54230790563168369472857986513385297274159211405060660409725030198895933468563140979364325429144324078319688887130455062389373779296875 : Int) = (-7372535580103209692434151925816175394914504423994523146885960923304818409548576707911764461678588898426366357952188114299518074113532 : Int) * 968633677575 * 55986893516790151516385537967893318397002784910176170848098369350046220922676596086205748016312279186778809833526611328125 := rfl
  have hBridge22 : (q11EdgeS004G012082P07LogY * q11EdgeS004G012082P07LogH0) = N3.frac (-7372535580103209692434151925816175394914504423994523146885960923304818409548576707911764461678588898426366357952188114299518074113532) (54230790563168369472857986513385297274159211405060660409725030198895933468563140979364325429144324078319688887130455062389373779296875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (54230790563168369472857986513385297274159211405060660409725030198895933468563140979364325429144324078319688887130455062389373779296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (54230790563168369472857986513385297274159211405060660409725030198895933468563140979364325429144324078319688887130455062389373779296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-7372535580103209692434151925816175394914504423994523146885960923304818409548576707911764461678588898426366357952188114299518074113532 : Int) * (54230790563168369472857986513385297274159211405060660409725030198895933468563140979364325429144324078319688887130455062389373779296875 : Int) = (-14745071160206419384868303851632350789829008847989046293771921846609636819097153415823528923357177796852732715904376228599036148227064 : Int) * 1 * 54230790563168369472857986513385297274159211405060660409725030198895933468563140979364325429144324078319688887130455062389373779296875 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G012082P07LogY * q11EdgeS004G012082P07LogH0)) = N3.frac (-14745071160206419384868303851632350789829008847989046293771921846609636819097153415823528923357177796852732715904376228599036148227064) (54230790563168369472857986513385297274159211405060660409725030198895933468563140979364325429144324078319688887130455062389373779296875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (968633677575 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (682204806506511468394945397690521460540304674796698577384807302546551970654114816856296801638846191135330163289234178907344093382358551025390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (660806550585743491815309343106290714042615563659290558481016623398382297970558713357812371267145873099196220578676161120406204348908183906972408294677734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (130877950201 : Int) * (25257933412278745712734637291063380125967239036546359463523656579461717999007645981965667700077970671641969174189943162332227178042401 : Int) * (660806550585743491815309343106290714042615563659290558481016623398382297970558713357812371267145873099196220578676161120406204348908183906972408294677734375 : Int) = (3305706551312391683322026110907590606461073417582577652894894201792216727660028058245940401342518849380296164481208475714737687625252118744472601 : Int) * 968633677575 * 682204806506511468394945397690521460540304674796698577384807302546551970654114816856296801638846191135330163289234178907344093382358551025390625 := rfl
  have hBridge32 : ((-q11EdgeS004G012082P07LogY) * q11EdgeS004G012082P07LogP6) = N3.frac (3305706551312391683322026110907590606461073417582577652894894201792216727660028058245940401342518849380296164481208475714737687625252118744472601) (660806550585743491815309343106290714042615563659290558481016623398382297970558713357812371267145873099196220578676161120406204348908183906972408294677734375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (968633677575 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (968633677575 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (938251201332469057880625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-130877950201 : Int) * (-130877950201 : Int) * (938251201332469057880625 : Int) = (17129037848815435940401 : Int) * 968633677575 * 968633677575 := rfl
  have hBridge37 : (q11EdgeS004G012082P07LogY * q11EdgeS004G012082P07LogY) = N3.frac (17129037848815435940401) (938251201332469057880625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G012082P07LogY ^ 2) = (q11EdgeS004G012082P07LogY * q11EdgeS004G012082P07LogY) := pow_two q11EdgeS004G012082P07LogY
  have hBridge39 : (q11EdgeS004G012082P07LogY ^ 2) = N3.frac (17129037848815435940401) (938251201332469057880625) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (938251201332469057880625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (938251201332469057880625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 938251201332469057880625 - (17129037848815435940401 : Int) * 1) * (938251201332469057880625 : Int) = (921122163483653621940224 : Int) * 1 * 938251201332469057880625 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G012082P07LogY ^ 2)) = N3.frac (921122163483653621940224) (938251201332469057880625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (660806550585743491815309343106290714042615563659290558481016623398382297970558713357812371267145873099196220578676161120406204348908183906972408294677734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (938251201332469057880625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (648742638064604609072470393294965414192051017171083827710071981402259107682735690116342711112710077537723221007393061276760467250872320000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (921122163483653621940224 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (3305706551312391683322026110907590606461073417582577652894894201792216727660028058245940401342518849380296164481208475714737687625252118744472601 : Int) * 938251201332469057880625 * (648742638064604609072470393294965414192051017171083827710071981402259107682735690116342711112710077537723221007393061276760467250872320000000000000000000000 : Int) = (3305706551312391683322026110907590606461073417582577652894894201792216727660028058245940401342518849380296164481208475714737687625252118744472601 : Int) * 660806550585743491815309343106290714042615563659290558481016623398382297970558713357812371267145873099196220578676161120406204348908183906972408294677734375 * (921122163483653621940224 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G012082P07LogY) * q11EdgeS004G012082P07LogP6) / ((1 : Rat) - (q11EdgeS004G012082P07LogY ^ 2))) = N3.frac (3305706551312391683322026110907590606461073417582577652894894201792216727660028058245940401342518849380296164481208475714737687625252118744472601) (648742638064604609072470393294965414192051017171083827710071981402259107682735690116342711112710077537723221007393061276760467250872320000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (648742638064604609072470393294965414192051017171083827710071981402259107682735690116342711112710077537723221007393061276760467250872320000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (324371319032302304536235196647482707096025508585541913855035990701129553841367845058171355556355038768861610503696530638380233625436160000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (3305706551312391683322026110907590606461073417582577652894894201792216727660028058245940401342518849380296164481208475714737687625252118744472601 : Int) * (324371319032302304536235196647482707096025508585541913855035990701129553841367845058171355556355038768861610503696530638380233625436160000000000000000000000 : Int) = (3305706551312391683322026110907590606461073417582577652894894201792216727660028058245940401342518849380296164481208475714737687625252118744472601 : Int) * 1 * 648742638064604609072470393294965414192051017171083827710071981402259107682735690116342711112710077537723221007393061276760467250872320000000000000000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G012082P07LogY) * q11EdgeS004G012082P07LogP6) / ((1 : Rat) - (q11EdgeS004G012082P07LogY ^ 2)))) = N3.frac (3305706551312391683322026110907590606461073417582577652894894201792216727660028058245940401342518849380296164481208475714737687625252118744472601) (324371319032302304536235196647482707096025508585541913855035990701129553841367845058171355556355038768861610503696530638380233625436160000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS004G012082P07LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS004G012082P07LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS004G012082P07LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G012082P07LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((837755727375 : Int) * 549755813888 - (418877863687 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS004G012082P07LogUp - q11EdgeS004G012082P07LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (837755727374 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (418877863687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (837755727374 : Int) = (1 : Int) * 1099511627776 * (418877863687 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G012082P07LogUp - q11EdgeS004G012082P07LogDown) / q11EdgeS004G012082P07LogDown) = N3.frac (1) (837755727374) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (54230790563168369472857986513385297274159211405060660409725030198895933468563140979364325429144324078319688887130455062389373779296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (324371319032302304536235196647482707096025508585541913855035990701129553841367845058171355556355038768861610503696530638380233625436160000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (4995318313097455489858022028371233689278792832217345473367554256797395129157064813895838875567867597040468801756926571831055597831716864000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-14745071160206419384868303851632350789829008847989046293771921846609636819097153415823528923357177796852732715904376228599036148227064 : Int) * 324371319032302304536235196647482707096025508585541913855035990701129553841367845058171355556355038768861610503696530638380233625436160000000000000000000000 - (3305706551312391683322026110907590606461073417582577652894894201792216727660028058245940401342518849380296164481208475714737687625252118744472601 : Int) * 54230790563168369472857986513385297274159211405060660409725030198895933468563140979364325429144324078319688887130455062389373779296875) * (4995318313097455489858022028371233689278792832217345473367554256797395129157064813895838875567867597040468801756926571831055597831716864000000000000000000000 : Int) = (-1358201184831884243157730546265848228707047332444099931792117386197290940228437990494381107810007008963850383076247486084341235961689523607193322351603580289 : Int) * 54230790563168369472857986513385297274159211405060660409725030198895933468563140979364325429144324078319688887130455062389373779296875 * 324371319032302304536235196647482707096025508585541913855035990701129553841367845058171355556355038768861610503696530638380233625436160000000000000000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G012082P07LogY * q11EdgeS004G012082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS004G012082P07LogY) * q11EdgeS004G012082P07LogP6) / ((1 : Rat) - (q11EdgeS004G012082P07LogY ^ 2))))) = N3.frac (-1358201184831884243157730546265848228707047332444099931792117386197290940228437990494381107810007008963850383076247486084341235961689523607193322351603580289) (4995318313097455489858022028371233689278792832217345473367554256797395129157064813895838875567867597040468801756926571831055597831716864000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G012082P07LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (4995318313097455489858022028371233689278792832217345473367554256797395129157064813895838875567867597040468801756926571831055597831716864000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (4995318313097455489858022028371233689278792832217345473367554256797395129157064813895838875567867597040468801756926571831055597831716864000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-1358201184831884243157730546265848228707047332444099931792117386197290940228437990494381107810007008963850383076247486084341235961689523607193322351603580289 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 4995318313097455489858022028371233689278792832217345473367554256797395129157064813895838875567867597040468801756926571831055597831716864000000000000000000000) * (4995318313097455489858022028371233689278792832217345473367554256797395129157064813895838875567867597040468801756926571831055597831716864000000000000000000000 : Int) = (2104289619891079153276637221021487846213476553696794318170551227677998826183470153410205758132660334926753895947258789317939870585468638210460811357213327999 : Int) * 4995318313097455489858022028371233689278792832217345473367554256797395129157064813895838875567867597040468801756926571831055597831716864000000000000000000000 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G012082P07LogY * q11EdgeS004G012082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS004G012082P07LogY) * q11EdgeS004G012082P07LogP6) / ((1 : Rat) - (q11EdgeS004G012082P07LogY ^ 2))))) + ((q11EdgeS004G012082P07LogK : Rat) * L2.lo)) = N3.frac (2104289619891079153276637221021487846213476553696794318170551227677998826183470153410205758132660334926753895947258789317939870585468638210460811357213327999) (4995318313097455489858022028371233689278792832217345473367554256797395129157064813895838875567867597040468801756926571831055597831716864000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (54230790563168369472857986513385297274159211405060660409725030198895933468563140979364325429144324078319688887130455062389373779296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (324371319032302304536235196647482707096025508585541913855035990701129553841367845058171355556355038768861610503696530638380233625436160000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (8325530521829092483096703380618722815464654720362242455612590427995658548595108023159731459279779328400781336261544286385092663052861440000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-14745071160206419384868303851632350789829008847989046293771921846609636819097153415823528923357177796852732715904376228599036148227064 : Int) * 324371319032302304536235196647482707096025508585541913855035990701129553841367845058171355556355038768861610503696530638380233625436160000000000000000000000 + (3305706551312391683322026110907590606461073417582577652894894201792216727660028058245940401342518849380296164481208475714737687625252118744472601 : Int) * 54230790563168369472857986513385297274159211405060660409725030198895933468563140979364325429144324078319688887130455062389373779296875) * (8325530521829092483096703380618722815464654720362242455612590427995658548595108023159731459279779328400781336261544286385092663052861440000000000000000000000 : Int) = (-2263668641216780802295514804032549707485155902941831450884289990813546998022062858804087072693386741004168004192223940363866691516126004713892595157123040297 : Int) * 54230790563168369472857986513385297274159211405060660409725030198895933468563140979364325429144324078319688887130455062389373779296875 * 324371319032302304536235196647482707096025508585541913855035990701129553841367845058171355556355038768861610503696530638380233625436160000000000000000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G012082P07LogY * q11EdgeS004G012082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS004G012082P07LogY) * q11EdgeS004G012082P07LogP6) / ((1 : Rat) - (q11EdgeS004G012082P07LogY ^ 2))))) = N3.frac (-2263668641216780802295514804032549707485155902941831450884289990813546998022062858804087072693386741004168004192223940363866691516126004713892595157123040297) (8325530521829092483096703380618722815464654720362242455612590427995658548595108023159731459279779328400781336261544286385092663052861440000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (8325530521829092483096703380618722815464654720362242455612590427995658548595108023159731459279779328400781336261544286385092663052861440000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (837755727374 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (8325530521829092483096703380618722815464654720362242455612590427995658548595108023159731459279779328400781336261544286385092663052861440000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-2263668641216780802295514804032549707485155902941831450884289990813546998022062858804087072693386741004168004192223940363866691516126004713892595157123040297 : Int) * 837755727374 + (1 : Int) * 8325530521829092483096703380618722815464654720362242455612590427995658548595108023159731459279779328400781336261544286385092663052861440000000000000000000000) * (8325530521829092483096703380618722815464654720362242455612590427995658548595108023159731459279779328400781336261544286385092663052861440000000000000000000000 : Int) = (-2263668641206842904827566705087373395518120215772135375838662865678360610179636387996412596549710700957777559939193181690666907418907444713892595157123040297 : Int) * 8325530521829092483096703380618722815464654720362242455612590427995658548595108023159731459279779328400781336261544286385092663052861440000000000000000000000 * 837755727374 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G012082P07LogY * q11EdgeS004G012082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS004G012082P07LogY) * q11EdgeS004G012082P07LogP6) / ((1 : Rat) - (q11EdgeS004G012082P07LogY ^ 2))))) + ((q11EdgeS004G012082P07LogUp - q11EdgeS004G012082P07LogDown) / q11EdgeS004G012082P07LogDown)) = N3.frac (-2263668641206842904827566705087373395518120215772135375838662865678360610179636387996412596549710700957777559939193181690666907418907444713892595157123040297) (8325530521829092483096703380618722815464654720362242455612590427995658548595108023159731459279779328400781336261544286385092663052861440000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G012082P07LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (8325530521829092483096703380618722815464654720362242455612590427995658548595108023159731459279779328400781336261544286385092663052861440000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (8325530521829092483096703380618722815464654720362242455612590427995658548595108023159731459279779328400781336261544286385092663052861440000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-2263668641206842904827566705087373395518120215772135375838662865678360610179636387996412596549710700957777559939193181690666907418907444713892595157123040297 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 8325530521829092483096703380618722815464654720362242455612590427995658548595108023159731459279779328400781336261544286385092663052861440000000000000000000000) * (8325530521829092483096703380618722815464654720362242455612590427995658548595108023159731459279779328400781336261544286385092663052861440000000000000000000000 : Int) = (3507149366664762755904705104246682488499182964509973763581249478834151242962489775605894505236663313549722636559263723308202384829284369268582720353958001623 : Int) * 8325530521829092483096703380618722815464654720362242455612590427995658548595108023159731459279779328400781336261544286385092663052861440000000000000000000000 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G012082P07LogY * q11EdgeS004G012082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS004G012082P07LogY) * q11EdgeS004G012082P07LogP6) / ((1 : Rat) - (q11EdgeS004G012082P07LogY ^ 2))))) + ((q11EdgeS004G012082P07LogUp - q11EdgeS004G012082P07LogDown) / q11EdgeS004G012082P07LogDown)) + ((q11EdgeS004G012082P07LogK : Rat) * L2.hi)) = N3.frac (3507149366664762755904705104246682488499182964509973763581249478834151242962489775605894505236663313549722636559263723308202384829284369268582720353958001623) (8325530521829092483096703380618722815464654720362242455612590427995658548595108023159731459279779328400781336261544286385092663052861440000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (4995318313097455489858022028371233689278792832217345473367554256797395129157064813895838875567867597040468801756926571831055597831716864000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (463171866187 : Int) * 4995318313097455489858022028371233689278792832217345473367554256797395129157064813895838875567867597040468801756926571831055597831716864000000000000000000000 ≤ (2104289619891079153276637221021487846213476553696794318170551227677998826183470153410205758132660334926753895947258789317939870585468638210460811357213327999 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3135524001746880363505819372836593322505911033823822234606342227102951912918228744896600711263268793612816259572780976450153853502520798427294067462686900224 rfl
  have hInt115 : (2104289619891079153276637221021487846213476553696794318170551227677998826183470153410205758132660334926753895947258789317939870585468638210460811357213327999 : Int) * 1099511627776 < ((463171866187 : Int)+1) * 4995318313097455489858022028371233689278792832217345473367554256797395129157064813895838875567867597040468801756926571831055597831716864000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1859794311350575126352202655534640366772881798393523238761212029694443216238836068999238164304598803427652542184145595380901744329196065572705932537313099775 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G012082P07LogY * q11EdgeS004G012082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS004G012082P07LogY) * q11EdgeS004G012082P07LogP6) / ((1 : Rat) - (q11EdgeS004G012082P07LogY ^ 2))))) + ((q11EdgeS004G012082P07LogK : Rat) * L2.lo))) = N3.frac (463171866187) 1099511627776 := root129_rdn_cert (463171866187 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (8325530521829092483096703380618722815464654720362242455612590427995658548595108023159731459279779328400781336261544286385092663052861440000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((463171866212 : Int)-1) * 8325530521829092483096703380618722815464654720362242455612590427995658548595108023159731459279779328400781336261544286385092663052861440000000000000000000000 < (3507149366664762755904705104246682488499182964509973763581249478834151242962489775605894505236663313549722636559263723308202384829284369268582720353958001623 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2919331257229987524439138891482762615480310875333761942144901730328982374162215173076090484267287169792711188860468119733983019292053552886569248844779880447 rfl
  have hInt119 : (3507149366664762755904705104246682488499182964509973763581249478834151242962489775605894505236663313549722636559263723308202384829284369268582720353958001623 : Int) * 1099511627776 ≤ (463171866212 : Int) * 8325530521829092483096703380618722815464654720362242455612590427995658548595108023159731459279779328400781336261544286385092663052861440000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5406199264599104958657564489135960199984343845028480513467688697666676174432892850083640975012492158608070147401076166651109643760807887113430751155220119552 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G012082P07LogY * q11EdgeS004G012082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS004G012082P07LogY) * q11EdgeS004G012082P07LogP6) / ((1 : Rat) - (q11EdgeS004G012082P07LogY ^ 2))))) + ((q11EdgeS004G012082P07LogUp - q11EdgeS004G012082P07LogDown) / q11EdgeS004G012082P07LogDown)) + ((q11EdgeS004G012082P07LogK : Rat) * L2.hi))) = N3.frac (463171866212) 1099511627776 := root129_rup_cert (463171866212 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G012082P07LogPositive.lo = N3.frac (463171866187) (1099511627776) := rfl
  have hBridge122 : q11EdgeS004G012082P07LogPositive.hi = N3.frac (115792966553) (274877906944) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (463171866187 : Int) * 1099511627776 = (463171866187 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G012082P07LogY * q11EdgeS004G012082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS004G012082P07LogY) * q11EdgeS004G012082P07LogP6) / ((1 : Rat) - (q11EdgeS004G012082P07LogY ^ 2))))) + ((q11EdgeS004G012082P07LogK : Rat) * L2.lo))) = q11EdgeS004G012082P07LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (463171866212 : Int) * 274877906944 = (115792966553 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G012082P07LogY * q11EdgeS004G012082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS004G012082P07LogY) * q11EdgeS004G012082P07LogP6) / ((1 : Rat) - (q11EdgeS004G012082P07LogY ^ 2))))) + ((q11EdgeS004G012082P07LogUp - q11EdgeS004G012082P07LogDown) / q11EdgeS004G012082P07LogDown)) + ((q11EdgeS004G012082P07LogK : Rat) * L2.hi))) = q11EdgeS004G012082P07LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G012082P07LogValue : QI := ⟨((463171866187 : Rat) / 1099511627776), ((115792966553 : Rat) / 274877906944)⟩
theorem q11EdgeS004G012082P07LogValue_exact : logI q11EdgeS004G012082P07LogArgument = q11EdgeS004G012082P07LogValue := by
  refine q11LogI082_exact q11EdgeS004G012082P07LogArgument q11EdgeS004G012082P07LogK q11EdgeS004G012082P07LogPositive q11EdgeS004G012082P07LogValue q11EdgeS004G012082P07LogK_exact q11EdgeS004G012082P07LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G012082P07LogArgument = N3.frac (735268414095353188308423644288635358180969) (482501130352082167897610048295026812890625) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (482501130352082167897610048295026812890625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 482501130352082167897610048295026812890624 rfl
  have hInt7 : (0 : Int) * 482501130352082167897610048295026812890625 < (735268414095353188308423644288635358180969 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 735268414095353188308423644288635358180968 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G012082P07LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G012082P07LogPositive.lo = N3.frac (463171866187) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G012082P07LogPositive.hi = N3.frac (115792966553) (274877906944) := rfl
  have hBridge11 : q11EdgeS004G012082P07LogValue.lo = N3.frac (463171866187) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G012082P07LogValue.hi = N3.frac (115792966553) (274877906944) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (463171866187 : Int) * 1099511627776 = (463171866187 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G012082P07LogPositive.lo = q11EdgeS004G012082P07LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (115792966553 : Int) * 274877906944 = (115792966553 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS004G012082P07LogPositive.hi = q11EdgeS004G012082P07LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G012082P07AtanMagnitude : Rat := ((712091733672887479187 : Rat) / 477696322918750000000)
def q11EdgeS004G012082P07AtanReduced : Rat := ((477696322918750000000 : Rat) / 712091733672887479187)
def q11EdgeS004G012082P07AtanRatio : Rat := ((-225489909343662437561 : Rat) / 4281455903447799916748)
def q11EdgeS004G012082P07AtanDown : Rat := ((-7238448289 : Rat) / 137438953472)
def q11EdgeS004G012082P07AtanUp : Rat := ((-57907586311 : Rat) / 1099511627776)
def q11EdgeS004G012082P07AtanIndex : Nat := 3
theorem q11EdgeS004G012082P07AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G012082P07AtanArgument = q11EdgeS004G012082P07AtanMagnitude := by
  have hBridge1 : q11EdgeS004G012082P07AtanArgument = N3.frac (712091733672887479187) (477696322918750000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (477696322918750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 477696322918749999999 rfl
  have hInt5 : (0 : Int) * 477696322918750000000 ≤ (712091733672887479187 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 712091733672887479187 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G012082P07AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G012082P07AtanMagnitude = N3.frac (712091733672887479187) (477696322918750000000) := rfl
  have hInt8 : (477696322918750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (477696322918750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (712091733672887479187 : Int) * 477696322918750000000 = (712091733672887479187 : Int) * 477696322918750000000 := rfl
  have hBridge11 : q11EdgeS004G012082P07AtanArgument = q11EdgeS004G012082P07AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G012082P07AtanReduced_exact : q11AtanPArg082 q11EdgeS004G012082P07AtanMagnitude = q11EdgeS004G012082P07AtanReduced := by
  have hBridge1 : q11EdgeS004G012082P07AtanMagnitude = N3.frac (712091733672887479187) (477696322918750000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (477696322918750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 477696322918749999999 rfl
  have hInt5 : (1 : Int) * 477696322918750000000 < (712091733672887479187 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 234395410754137479186 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G012082P07AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (477696322918750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (712091733672887479187 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (712091733672887479187 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 477696322918750000000 * (712091733672887479187 : Int) = (477696322918750000000 : Int) * 1 * (712091733672887479187 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G012082P07AtanMagnitude) = N3.frac (477696322918750000000) (712091733672887479187) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G012082P07AtanReduced = N3.frac (477696322918750000000) (712091733672887479187) := rfl
  have hInt14 : (712091733672887479187 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (712091733672887479187 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (477696322918750000000 : Int) * 712091733672887479187 = (477696322918750000000 : Int) * 712091733672887479187 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G012082P07AtanMagnitude) = q11EdgeS004G012082P07AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G012082P07AtanIndex_exact : atIdx q11EdgeS004G012082P07AtanReduced = q11EdgeS004G012082P07AtanIndex := by
  have hBridge1 : q11EdgeS004G012082P07AtanReduced = N3.frac (477696322918750000000) (712091733672887479187) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (712091733672887479187 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 712091733672887479186 rfl
  have hInt12 : (1 : Int) * 712091733672887479187 ≤ (477696322918750000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3109478849677112520813 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G012082P07AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (712091733672887479187 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 712091733672887479186 rfl
  have hInt24 : (3 : Int) * 712091733672887479187 ≤ (477696322918750000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1685295382331337562439 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G012082P07AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt35 : 0 < (712091733672887479187 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 712091733672887479186 rfl
  have hInt36 : (5 : Int) * 712091733672887479187 ≤ (477696322918750000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 261111914985562604065 rfl
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS004G012082P07AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS004G012082P07AtanIndex]
theorem q11EdgeS004G012082P07AtanRatio_exact : (q11EdgeS004G012082P07AtanReduced - (q11EdgeS004G012082P07AtanIndex : Rat) / 4) / (1 + q11EdgeS004G012082P07AtanReduced * ((q11EdgeS004G012082P07AtanIndex : Rat) / 4)) = q11EdgeS004G012082P07AtanRatio := by
  have hBridge1 : q11EdgeS004G012082P07AtanReduced = N3.frac (477696322918750000000) (712091733672887479187) := rfl
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS004G012082P07AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS004G012082P07AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G012082P07AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G012082P07AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (712091733672887479187 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2848366934691549916748 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((477696322918750000000 : Int) * 4 - (3 : Int) * 712091733672887479187) * (2848366934691549916748 : Int) = (-225489909343662437561 : Int) * 712091733672887479187 * 4 := rfl
  have hBridge16 : (q11EdgeS004G012082P07AtanReduced - ((q11EdgeS004G012082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (-225489909343662437561) (2848366934691549916748) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (712091733672887479187 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (712091733672887479187 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (477696322918750000000 : Int) * (3 : Int) * (712091733672887479187 : Int) = (358272242189062500000 : Int) * 712091733672887479187 * 4 := rfl
  have hBridge22 : (q11EdgeS004G012082P07AtanReduced * ((q11EdgeS004G012082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (358272242189062500000) (712091733672887479187) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (712091733672887479187 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (712091733672887479187 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 712091733672887479187 + (358272242189062500000 : Int) * 1) * (712091733672887479187 : Int) = (1070363975861949979187 : Int) * 1 * 712091733672887479187 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G012082P07AtanReduced * ((q11EdgeS004G012082P07AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1070363975861949979187) (712091733672887479187) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2848366934691549916748 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (712091733672887479187 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4281455903447799916748 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1070363975861949979187 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-225489909343662437561 : Int) * 712091733672887479187 * (4281455903447799916748 : Int) = (-225489909343662437561 : Int) * 2848366934691549916748 * (1070363975861949979187 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G012082P07AtanReduced - ((q11EdgeS004G012082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G012082P07AtanReduced * ((q11EdgeS004G012082P07AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-225489909343662437561) (4281455903447799916748) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G012082P07AtanRatio = N3.frac (-225489909343662437561) (4281455903447799916748) := rfl
  have hInt35 : (4281455903447799916748 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (4281455903447799916748 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-225489909343662437561 : Int) * 4281455903447799916748 = (-225489909343662437561 : Int) * 4281455903447799916748 := rfl
  have hBridge38 : ((q11EdgeS004G012082P07AtanReduced - ((q11EdgeS004G012082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G012082P07AtanReduced * ((q11EdgeS004G012082P07AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G012082P07AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G012082P07AtanDown_exact : rdn q11EdgeS004G012082P07AtanRatio = q11EdgeS004G012082P07AtanDown := by
  have hBridge1 : q11EdgeS004G012082P07AtanRatio = N3.frac (-225489909343662437561) (4281455903447799916748) := rfl
  have hInt2 : 0 < (4281455903447799916748 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-57907586312 : Int) * 4281455903447799916748 ≤ (-225489909343662437561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 412453553428151059040 rfl
  have hInt4 : (-225489909343662437561 : Int) * 1099511627776 < ((-57907586312 : Int)+1) * 4281455903447799916748 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3869002350019648857707 rfl
  have hBridge5 : (rdn q11EdgeS004G012082P07AtanRatio) = N3.frac (-57907586312) 1099511627776 := root129_rdn_cert (-57907586312 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G012082P07AtanDown = N3.frac (-7238448289) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-57907586312 : Int) * 137438953472 = (-7238448289 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G012082P07AtanRatio) = q11EdgeS004G012082P07AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G012082P07AtanUp_exact : rup q11EdgeS004G012082P07AtanRatio = q11EdgeS004G012082P07AtanUp := by
  have hBridge1 : q11EdgeS004G012082P07AtanRatio = N3.frac (-225489909343662437561) (4281455903447799916748) := rfl
  have hInt2 : 0 < (4281455903447799916748 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-57907586311 : Int)-1) * 4281455903447799916748 < (-225489909343662437561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 412453553428151059039 rfl
  have hInt4 : (-225489909343662437561 : Int) * 1099511627776 ≤ (-57907586311 : Int) * 4281455903447799916748 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3869002350019648857708 rfl
  have hBridge5 : (rup q11EdgeS004G012082P07AtanRatio) = N3.frac (-57907586311) 1099511627776 := root129_rup_cert (-57907586311 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G012082P07AtanUp = N3.frac (-57907586311) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-57907586311 : Int) * 1099511627776 = (-57907586311 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G012082P07AtanRatio) = q11EdgeS004G012082P07AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G012082P07AtanH0 : Rat := ((8325313020070187010440439490391516655070634766132857931407691601285094312327759882236890427619380934081244119685637 : Rat) / (3465 * 2 ^ 370))
def q11EdgeS004G012082P07AtanH1 : Rat := ((146804290615302262095103527126733472752736656417765717649086126107832319345025471187631560763 : Rat) / (3465 * 2 ^ 296))
def q11EdgeS004G012082P07AtanH2 : Rat := ((4661576551296837014356148516668718509937562517857846166466161348134277 : Rat) / (3465 * 2 ^ 222))
def q11EdgeS004G012082P07AtanH3 : Rat := ((35248345206161324100371253251426474713448215999 : Rat) / (693 * 2 ^ 148))
def q11EdgeS004G012082P07AtanH4 : Rat := ((207312569043571646154935 : Rat) / (99 * 2 ^ 74))
def q11EdgeS004G012082P07AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G012082P07AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G012082P07AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G012082P07AtanP1 : Rat := ((52395133632527027521 : Rat) / (1 * 2 ^ 74))
def q11EdgeS004G012082P07AtanP2 : Rat := ((2745250028370364866205351130551891405441 : Rat) / (1 * 2 ^ 148))
def q11EdgeS004G012082P07AtanP3 : Rat := ((143837742091163880670404386304050330981702797580982776141761 : Rat) / (1 * 2 ^ 222))
def q11EdgeS004G012082P07AtanP4 : Rat := ((7536397718267489102778083023914130716421497824360355219605779120059642244404481 : Rat) / (1 * 2 ^ 296))
def q11EdgeS004G012082P07AtanP5 : Rat := ((394870565556496868067890013675503177889245923373303652643713034777068571572603780878820361742721601 : Rat) / (1 * 2 ^ 370))
def q11EdgeS004G012082P07AtanP6 : Rat := ((20689296049884177503487679444628380623955764389126068393135842723437832313727876726257159694184270584421574637168181121 : Rat) / (1 * 2 ^ 444))
theorem q11EdgeS004G012082P07AtanH6_exact : hsum (-q11EdgeS004G012082P07AtanDown ^ 2) 6 0 = q11EdgeS004G012082P07AtanH6 := by
  have hBridge1 : q11EdgeS004G012082P07AtanDown = N3.frac (-7238448289) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-7238448289 : Int) * (-7238448289 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (52395133632527027521 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS004G012082P07AtanDown * q11EdgeS004G012082P07AtanDown) = N3.frac (52395133632527027521) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G012082P07AtanDown ^ 2) = (q11EdgeS004G012082P07AtanDown * q11EdgeS004G012082P07AtanDown) := pow_two q11EdgeS004G012082P07AtanDown
  have hBridge8 : (q11EdgeS004G012082P07AtanDown ^ 2) = N3.frac (52395133632527027521) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G012082P07AtanDown ^ 2)) = N3.frac (-52395133632527027521) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (52395133632527027521) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G012082P07AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G012082P07AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G012082P07AtanH5_exact : hsum (-q11EdgeS004G012082P07AtanDown ^ 2) 5 1 = q11EdgeS004G012082P07AtanH5 := by
  have hBridge1 : q11EdgeS004G012082P07AtanDown = N3.frac (-7238448289) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-7238448289 : Int) * (-7238448289 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (52395133632527027521 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS004G012082P07AtanDown * q11EdgeS004G012082P07AtanDown) = N3.frac (52395133632527027521) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G012082P07AtanDown ^ 2) = (q11EdgeS004G012082P07AtanDown * q11EdgeS004G012082P07AtanDown) := pow_two q11EdgeS004G012082P07AtanDown
  have hBridge8 : (q11EdgeS004G012082P07AtanDown ^ 2) = N3.frac (52395133632527027521) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G012082P07AtanDown ^ 2)) = N3.frac (-52395133632527027521) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (52395133632527027521) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G012082P07AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G012082P07AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-52395133632527027521 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G012082P07AtanDown ^ 2)) * q11EdgeS004G012082P07AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G012082P07AtanDown ^ 2)) * q11EdgeS004G012082P07AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G012082P07AtanDown ^ 2)) * q11EdgeS004G012082P07AtanH6)) = q11EdgeS004G012082P07AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G012082P07AtanDown ^ 2) 5 0 q11EdgeS004G012082P07AtanH6 q11EdgeS004G012082P07AtanH5 q11EdgeS004G012082P07AtanH6_exact hBridge33
private theorem root158SharedFracBridge_3b7816f3e96b43aa : q11EdgeS004G012082P07AtanH4 = N3.frac (207312569043571646154935) (((99 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS004G012082P07AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G012082P07AtanH4_exact : hsum (-q11EdgeS004G012082P07AtanDown ^ 2) 4 2 = q11EdgeS004G012082P07AtanH4 := by
  have hBridge1 : q11EdgeS004G012082P07AtanDown = N3.frac (-7238448289) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-7238448289 : Int) * (-7238448289 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (52395133632527027521 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS004G012082P07AtanDown * q11EdgeS004G012082P07AtanDown) = N3.frac (52395133632527027521) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G012082P07AtanDown ^ 2) = (q11EdgeS004G012082P07AtanDown * q11EdgeS004G012082P07AtanDown) := pow_two q11EdgeS004G012082P07AtanDown
  have hBridge8 : (q11EdgeS004G012082P07AtanDown ^ 2) = N3.frac (52395133632527027521) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G012082P07AtanDown ^ 2)) = N3.frac (-52395133632527027521) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (52395133632527027521) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G012082P07AtanH4 = N3.frac (207312569043571646154935) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_3b7816f3e96b43aa
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G012082P07AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-52395133632527027521 : Int) * (1 : Int) * (((11 * 2 ^ 74 : Nat) : Int) : Int) = (-52395133632527027521 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G012082P07AtanDown ^ 2)) * q11EdgeS004G012082P07AtanH5) = N3.frac (-52395133632527027521) (((11 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 74 : Nat) : Int) + (-52395133632527027521 : Int) * 9) * (((99 * 2 ^ 74 : Nat) : Int) : Int) = (207312569043571646154935 : Int) * 9 * ((11 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G012082P07AtanDown ^ 2)) * q11EdgeS004G012082P07AtanH5)) = N3.frac (207312569043571646154935) (((99 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (207312569043571646154935 : Int) * ((99 * 2 ^ 74 : Nat) : Int) = (207312569043571646154935 : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G012082P07AtanDown ^ 2)) * q11EdgeS004G012082P07AtanH5)) = q11EdgeS004G012082P07AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G012082P07AtanDown ^ 2) 4 1 q11EdgeS004G012082P07AtanH5 q11EdgeS004G012082P07AtanH4 q11EdgeS004G012082P07AtanH5_exact hBridge33
private theorem root158SharedFracBridge_4ccc44a56f0d4e6e : q11EdgeS004G012082P07AtanH3 = N3.frac (35248345206161324100371253251426474713448215999) (((693 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS004G012082P07AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G012082P07AtanH3_exact : hsum (-q11EdgeS004G012082P07AtanDown ^ 2) 3 3 = q11EdgeS004G012082P07AtanH3 := by
  have hBridge1 : q11EdgeS004G012082P07AtanDown = N3.frac (-7238448289) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-7238448289 : Int) * (-7238448289 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (52395133632527027521 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS004G012082P07AtanDown * q11EdgeS004G012082P07AtanDown) = N3.frac (52395133632527027521) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G012082P07AtanDown ^ 2) = (q11EdgeS004G012082P07AtanDown * q11EdgeS004G012082P07AtanDown) := pow_two q11EdgeS004G012082P07AtanDown
  have hBridge8 : (q11EdgeS004G012082P07AtanDown ^ 2) = N3.frac (52395133632527027521) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G012082P07AtanDown ^ 2)) = N3.frac (-52395133632527027521) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (52395133632527027521) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G012082P07AtanH3 = N3.frac (35248345206161324100371253251426474713448215999) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_4ccc44a56f0d4e6e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G012082P07AtanH4 = N3.frac (207312569043571646154935) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_3b7816f3e96b43aa
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-52395133632527027521 : Int) * (207312569043571646154935 : Int) * (((99 * 2 ^ 148 : Nat) : Int) : Int) = (-10862169758740422260189213206932844574966135 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G012082P07AtanDown ^ 2)) * q11EdgeS004G012082P07AtanH4) = N3.frac (-10862169758740422260189213206932844574966135) (((99 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 148 : Nat) : Int) + (-10862169758740422260189213206932844574966135 : Int) * 7) * (((693 * 2 ^ 148 : Nat) : Int) : Int) = (35248345206161324100371253251426474713448215999 : Int) * 7 * ((99 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G012082P07AtanDown ^ 2)) * q11EdgeS004G012082P07AtanH4)) = N3.frac (35248345206161324100371253251426474713448215999) (((693 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (35248345206161324100371253251426474713448215999 : Int) * ((693 * 2 ^ 148 : Nat) : Int) = (35248345206161324100371253251426474713448215999 : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G012082P07AtanDown ^ 2)) * q11EdgeS004G012082P07AtanH4)) = q11EdgeS004G012082P07AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G012082P07AtanDown ^ 2) 3 2 q11EdgeS004G012082P07AtanH4 q11EdgeS004G012082P07AtanH3 q11EdgeS004G012082P07AtanH4_exact hBridge33
private theorem root158SharedFracBridge_437a9ffc71089a38 : q11EdgeS004G012082P07AtanH2 = N3.frac (4661576551296837014356148516668718509937562517857846166466161348134277) (((3465 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS004G012082P07AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G012082P07AtanH2_exact : hsum (-q11EdgeS004G012082P07AtanDown ^ 2) 2 4 = q11EdgeS004G012082P07AtanH2 := by
  have hBridge1 : q11EdgeS004G012082P07AtanDown = N3.frac (-7238448289) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-7238448289 : Int) * (-7238448289 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (52395133632527027521 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS004G012082P07AtanDown * q11EdgeS004G012082P07AtanDown) = N3.frac (52395133632527027521) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G012082P07AtanDown ^ 2) = (q11EdgeS004G012082P07AtanDown * q11EdgeS004G012082P07AtanDown) := pow_two q11EdgeS004G012082P07AtanDown
  have hBridge8 : (q11EdgeS004G012082P07AtanDown ^ 2) = N3.frac (52395133632527027521) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G012082P07AtanDown ^ 2)) = N3.frac (-52395133632527027521) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (52395133632527027521) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G012082P07AtanH2 = N3.frac (4661576551296837014356148516668718509937562517857846166466161348134277) (((3465 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_437a9ffc71089a38
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G012082P07AtanH3 = N3.frac (35248345206161324100371253251426474713448215999) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_4ccc44a56f0d4e6e
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-52395133632527027521 : Int) * (35248345206161324100371253251426474713448215999 : Int) * (((693 * 2 ^ 222 : Nat) : Int) : Int) = (-1846841757402266013982369431486500854014550669461603177007825508479 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G012082P07AtanDown ^ 2)) * q11EdgeS004G012082P07AtanH3) = N3.frac (-1846841757402266013982369431486500854014550669461603177007825508479) (((693 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 222 : Nat) : Int) + (-1846841757402266013982369431486500854014550669461603177007825508479 : Int) * 5) * (((3465 * 2 ^ 222 : Nat) : Int) : Int) = (4661576551296837014356148516668718509937562517857846166466161348134277 : Int) * 5 * ((693 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G012082P07AtanDown ^ 2)) * q11EdgeS004G012082P07AtanH3)) = N3.frac (4661576551296837014356148516668718509937562517857846166466161348134277) (((3465 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (4661576551296837014356148516668718509937562517857846166466161348134277 : Int) * ((3465 * 2 ^ 222 : Nat) : Int) = (4661576551296837014356148516668718509937562517857846166466161348134277 : Int) * ((3465 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G012082P07AtanDown ^ 2)) * q11EdgeS004G012082P07AtanH3)) = q11EdgeS004G012082P07AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G012082P07AtanDown ^ 2) 2 3 q11EdgeS004G012082P07AtanH3 q11EdgeS004G012082P07AtanH2 q11EdgeS004G012082P07AtanH3_exact hBridge33
private theorem root158SharedFracBridge_358006cc06e15f1e : q11EdgeS004G012082P07AtanH1 = N3.frac (146804290615302262095103527126733472752736656417765717649086126107832319345025471187631560763) (((3465 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS004G012082P07AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G012082P07AtanH1_exact : hsum (-q11EdgeS004G012082P07AtanDown ^ 2) 1 5 = q11EdgeS004G012082P07AtanH1 := by
  have hBridge1 : q11EdgeS004G012082P07AtanDown = N3.frac (-7238448289) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-7238448289 : Int) * (-7238448289 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (52395133632527027521 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS004G012082P07AtanDown * q11EdgeS004G012082P07AtanDown) = N3.frac (52395133632527027521) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G012082P07AtanDown ^ 2) = (q11EdgeS004G012082P07AtanDown * q11EdgeS004G012082P07AtanDown) := pow_two q11EdgeS004G012082P07AtanDown
  have hBridge8 : (q11EdgeS004G012082P07AtanDown ^ 2) = N3.frac (52395133632527027521) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G012082P07AtanDown ^ 2)) = N3.frac (-52395133632527027521) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (52395133632527027521) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G012082P07AtanH1 = N3.frac (146804290615302262095103527126733472752736656417765717649086126107832319345025471187631560763) (((3465 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_358006cc06e15f1e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G012082P07AtanH2 = N3.frac (4661576551296837014356148516668718509937562517857846166466161348134277) (((3465 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_437a9ffc71089a38
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-52395133632527027521 : Int) * (4661576551296837014356148516668718509937562517857846166466161348134277 : Int) * (((3465 * 2 ^ 296 : Nat) : Int) : Int) = (-244243926343452257399896005318513248166218249994055443710262579937080731640397289982437317 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((3465 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G012082P07AtanDown ^ 2)) * q11EdgeS004G012082P07AtanH2) = N3.frac (-244243926343452257399896005318513248166218249994055443710262579937080731640397289982437317) (((3465 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) + (-244243926343452257399896005318513248166218249994055443710262579937080731640397289982437317 : Int) * 3) * (((3465 * 2 ^ 296 : Nat) : Int) : Int) = (146804290615302262095103527126733472752736656417765717649086126107832319345025471187631560763 : Int) * 3 * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G012082P07AtanDown ^ 2)) * q11EdgeS004G012082P07AtanH2)) = N3.frac (146804290615302262095103527126733472752736656417765717649086126107832319345025471187631560763) (((3465 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (146804290615302262095103527126733472752736656417765717649086126107832319345025471187631560763 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) = (146804290615302262095103527126733472752736656417765717649086126107832319345025471187631560763 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G012082P07AtanDown ^ 2)) * q11EdgeS004G012082P07AtanH2)) = q11EdgeS004G012082P07AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G012082P07AtanDown ^ 2) 1 4 q11EdgeS004G012082P07AtanH2 q11EdgeS004G012082P07AtanH1 q11EdgeS004G012082P07AtanH2_exact hBridge33
private theorem root158SharedFracBridge_e027b73f51b1245d : q11EdgeS004G012082P07AtanH0 = N3.frac (8325313020070187010440439490391516655070634766132857931407691601285094312327759882236890427619380934081244119685637) (((3465 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS004G012082P07AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G012082P07AtanH0_exact : hsum (-q11EdgeS004G012082P07AtanDown ^ 2) 0 6 = q11EdgeS004G012082P07AtanH0 := by
  have hBridge1 : q11EdgeS004G012082P07AtanDown = N3.frac (-7238448289) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-7238448289 : Int) * (-7238448289 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (52395133632527027521 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS004G012082P07AtanDown * q11EdgeS004G012082P07AtanDown) = N3.frac (52395133632527027521) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G012082P07AtanDown ^ 2) = (q11EdgeS004G012082P07AtanDown * q11EdgeS004G012082P07AtanDown) := pow_two q11EdgeS004G012082P07AtanDown
  have hBridge8 : (q11EdgeS004G012082P07AtanDown ^ 2) = N3.frac (52395133632527027521) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G012082P07AtanDown ^ 2)) = N3.frac (-52395133632527027521) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (52395133632527027521) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G012082P07AtanH0 = N3.frac (8325313020070187010440439490391516655070634766132857931407691601285094312327759882236890427619380934081244119685637) (((3465 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_e027b73f51b1245d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G012082P07AtanH1 = N3.frac (146804290615302262095103527126733472752736656417765717649086126107832319345025471187631560763) (((3465 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_358006cc06e15f1e
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-52395133632527027521 : Int) * (146804290615302262095103527126733472752736656417765717649086126107832319345025471187631560763 : Int) * (((3465 * 2 ^ 370 : Nat) : Int) : Int) = (-7691830424617095427899983912537411982667026601686301041089932266628462222889212523267810489519987268546284758523 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G012082P07AtanDown ^ 2)) * q11EdgeS004G012082P07AtanH1) = N3.frac (-7691830424617095427899983912537411982667026601686301041089932266628462222889212523267810489519987268546284758523) (((3465 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) + (-7691830424617095427899983912537411982667026601686301041089932266628462222889212523267810489519987268546284758523 : Int) * 1) * (((3465 * 2 ^ 370 : Nat) : Int) : Int) = (8325313020070187010440439490391516655070634766132857931407691601285094312327759882236890427619380934081244119685637 : Int) * 1 * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G012082P07AtanDown ^ 2)) * q11EdgeS004G012082P07AtanH1)) = N3.frac (8325313020070187010440439490391516655070634766132857931407691601285094312327759882236890427619380934081244119685637) (((3465 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8325313020070187010440439490391516655070634766132857931407691601285094312327759882236890427619380934081244119685637 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) = (8325313020070187010440439490391516655070634766132857931407691601285094312327759882236890427619380934081244119685637 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G012082P07AtanDown ^ 2)) * q11EdgeS004G012082P07AtanH1)) = q11EdgeS004G012082P07AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G012082P07AtanDown ^ 2) 0 5 q11EdgeS004G012082P07AtanH1 q11EdgeS004G012082P07AtanH0 q11EdgeS004G012082P07AtanH1_exact hBridge33
theorem q11EdgeS004G012082P07AtanP0_exact : (q11EdgeS004G012082P07AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G012082P07AtanP0 := by
  have hBridge1 : q11EdgeS004G012082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G012082P07AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_b9fc3b6d13a1a82e : q11EdgeS004G012082P07AtanP1 = N3.frac (52395133632527027521) (((1 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS004G012082P07AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G012082P07AtanP1_exact : (q11EdgeS004G012082P07AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G012082P07AtanP1 := by
  have hBridge1 : q11EdgeS004G012082P07AtanP1 = N3.frac (52395133632527027521) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_b9fc3b6d13a1a82e
  have hBridge2 : q11EdgeS004G012082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G012082P07AtanDown = N3.frac (-7238448289) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-7238448289 : Int) * (-7238448289 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (52395133632527027521 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS004G012082P07AtanDown * q11EdgeS004G012082P07AtanDown) = N3.frac (52395133632527027521) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G012082P07AtanDown ^ 2) = (q11EdgeS004G012082P07AtanDown * q11EdgeS004G012082P07AtanDown) := pow_two q11EdgeS004G012082P07AtanDown
  have hBridge10 : (q11EdgeS004G012082P07AtanDown ^ 2) = N3.frac (52395133632527027521) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (52395133632527027521 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (52395133632527027521 : Int) * 1 * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G012082P07AtanP0 * (q11EdgeS004G012082P07AtanDown ^ 2)) = N3.frac (52395133632527027521) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (52395133632527027521 : Int) * ((1 * 2 ^ 74 : Nat) : Int) = (52395133632527027521 : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G012082P07AtanP0 * (q11EdgeS004G012082P07AtanDown ^ 2)) = q11EdgeS004G012082P07AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G012082P07AtanDown ^ 2) 0 q11EdgeS004G012082P07AtanP0 q11EdgeS004G012082P07AtanP1 q11EdgeS004G012082P07AtanP0_exact hBridge19
private theorem root158SharedFracBridge_7a533c654a7a6467 : q11EdgeS004G012082P07AtanP2 = N3.frac (2745250028370364866205351130551891405441) (((1 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS004G012082P07AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G012082P07AtanP2_exact : (q11EdgeS004G012082P07AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G012082P07AtanP2 := by
  have hBridge1 : q11EdgeS004G012082P07AtanP2 = N3.frac (2745250028370364866205351130551891405441) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_7a533c654a7a6467
  have hBridge2 : q11EdgeS004G012082P07AtanP1 = N3.frac (52395133632527027521) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_b9fc3b6d13a1a82e
  have hBridge3 : q11EdgeS004G012082P07AtanDown = N3.frac (-7238448289) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-7238448289 : Int) * (-7238448289 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (52395133632527027521 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS004G012082P07AtanDown * q11EdgeS004G012082P07AtanDown) = N3.frac (52395133632527027521) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G012082P07AtanDown ^ 2) = (q11EdgeS004G012082P07AtanDown * q11EdgeS004G012082P07AtanDown) := pow_two q11EdgeS004G012082P07AtanDown
  have hBridge10 : (q11EdgeS004G012082P07AtanDown ^ 2) = N3.frac (52395133632527027521) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (52395133632527027521 : Int) * (52395133632527027521 : Int) * (((1 * 2 ^ 148 : Nat) : Int) : Int) = (2745250028370364866205351130551891405441 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G012082P07AtanP1 * (q11EdgeS004G012082P07AtanDown ^ 2)) = N3.frac (2745250028370364866205351130551891405441) (((1 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2745250028370364866205351130551891405441 : Int) * ((1 * 2 ^ 148 : Nat) : Int) = (2745250028370364866205351130551891405441 : Int) * ((1 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G012082P07AtanP1 * (q11EdgeS004G012082P07AtanDown ^ 2)) = q11EdgeS004G012082P07AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G012082P07AtanDown ^ 2) 1 q11EdgeS004G012082P07AtanP1 q11EdgeS004G012082P07AtanP2 q11EdgeS004G012082P07AtanP1_exact hBridge19
private theorem root158SharedFracBridge_fdde1d2ebbd18dac : q11EdgeS004G012082P07AtanP3 = N3.frac (143837742091163880670404386304050330981702797580982776141761) (((1 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS004G012082P07AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G012082P07AtanP3_exact : (q11EdgeS004G012082P07AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G012082P07AtanP3 := by
  have hBridge1 : q11EdgeS004G012082P07AtanP3 = N3.frac (143837742091163880670404386304050330981702797580982776141761) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_fdde1d2ebbd18dac
  have hBridge2 : q11EdgeS004G012082P07AtanP2 = N3.frac (2745250028370364866205351130551891405441) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_7a533c654a7a6467
  have hBridge3 : q11EdgeS004G012082P07AtanDown = N3.frac (-7238448289) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-7238448289 : Int) * (-7238448289 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (52395133632527027521 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS004G012082P07AtanDown * q11EdgeS004G012082P07AtanDown) = N3.frac (52395133632527027521) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G012082P07AtanDown ^ 2) = (q11EdgeS004G012082P07AtanDown * q11EdgeS004G012082P07AtanDown) := pow_two q11EdgeS004G012082P07AtanDown
  have hBridge10 : (q11EdgeS004G012082P07AtanDown ^ 2) = N3.frac (52395133632527027521) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2745250028370364866205351130551891405441 : Int) * (52395133632527027521 : Int) * (((1 * 2 ^ 222 : Nat) : Int) : Int) = (143837742091163880670404386304050330981702797580982776141761 : Int) * ((1 * 2 ^ 148 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G012082P07AtanP2 * (q11EdgeS004G012082P07AtanDown ^ 2)) = N3.frac (143837742091163880670404386304050330981702797580982776141761) (((1 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (143837742091163880670404386304050330981702797580982776141761 : Int) * ((1 * 2 ^ 222 : Nat) : Int) = (143837742091163880670404386304050330981702797580982776141761 : Int) * ((1 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G012082P07AtanP2 * (q11EdgeS004G012082P07AtanDown ^ 2)) = q11EdgeS004G012082P07AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G012082P07AtanDown ^ 2) 2 q11EdgeS004G012082P07AtanP2 q11EdgeS004G012082P07AtanP3 q11EdgeS004G012082P07AtanP2_exact hBridge19
private theorem root158SharedFracBridge_8a42c1253c7463fb : q11EdgeS004G012082P07AtanP4 = N3.frac (7536397718267489102778083023914130716421497824360355219605779120059642244404481) (((1 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS004G012082P07AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G012082P07AtanP4_exact : (q11EdgeS004G012082P07AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G012082P07AtanP4 := by
  have hBridge1 : q11EdgeS004G012082P07AtanP4 = N3.frac (7536397718267489102778083023914130716421497824360355219605779120059642244404481) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_8a42c1253c7463fb
  have hBridge2 : q11EdgeS004G012082P07AtanP3 = N3.frac (143837742091163880670404386304050330981702797580982776141761) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_fdde1d2ebbd18dac
  have hBridge3 : q11EdgeS004G012082P07AtanDown = N3.frac (-7238448289) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-7238448289 : Int) * (-7238448289 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (52395133632527027521 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS004G012082P07AtanDown * q11EdgeS004G012082P07AtanDown) = N3.frac (52395133632527027521) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G012082P07AtanDown ^ 2) = (q11EdgeS004G012082P07AtanDown * q11EdgeS004G012082P07AtanDown) := pow_two q11EdgeS004G012082P07AtanDown
  have hBridge10 : (q11EdgeS004G012082P07AtanDown ^ 2) = N3.frac (52395133632527027521) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (143837742091163880670404386304050330981702797580982776141761 : Int) * (52395133632527027521 : Int) * (((1 * 2 ^ 296 : Nat) : Int) : Int) = (7536397718267489102778083023914130716421497824360355219605779120059642244404481 : Int) * ((1 * 2 ^ 222 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G012082P07AtanP3 * (q11EdgeS004G012082P07AtanDown ^ 2)) = N3.frac (7536397718267489102778083023914130716421497824360355219605779120059642244404481) (((1 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7536397718267489102778083023914130716421497824360355219605779120059642244404481 : Int) * ((1 * 2 ^ 296 : Nat) : Int) = (7536397718267489102778083023914130716421497824360355219605779120059642244404481 : Int) * ((1 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G012082P07AtanP3 * (q11EdgeS004G012082P07AtanDown ^ 2)) = q11EdgeS004G012082P07AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G012082P07AtanDown ^ 2) 3 q11EdgeS004G012082P07AtanP3 q11EdgeS004G012082P07AtanP4 q11EdgeS004G012082P07AtanP3_exact hBridge19
private theorem root158SharedFracBridge_8a3cd9a5199b0a26 : q11EdgeS004G012082P07AtanP5 = N3.frac (394870565556496868067890013675503177889245923373303652643713034777068571572603780878820361742721601) (((1 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS004G012082P07AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G012082P07AtanP5_exact : (q11EdgeS004G012082P07AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G012082P07AtanP5 := by
  have hBridge1 : q11EdgeS004G012082P07AtanP5 = N3.frac (394870565556496868067890013675503177889245923373303652643713034777068571572603780878820361742721601) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_8a3cd9a5199b0a26
  have hBridge2 : q11EdgeS004G012082P07AtanP4 = N3.frac (7536397718267489102778083023914130716421497824360355219605779120059642244404481) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_8a42c1253c7463fb
  have hBridge3 : q11EdgeS004G012082P07AtanDown = N3.frac (-7238448289) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-7238448289 : Int) * (-7238448289 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (52395133632527027521 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS004G012082P07AtanDown * q11EdgeS004G012082P07AtanDown) = N3.frac (52395133632527027521) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G012082P07AtanDown ^ 2) = (q11EdgeS004G012082P07AtanDown * q11EdgeS004G012082P07AtanDown) := pow_two q11EdgeS004G012082P07AtanDown
  have hBridge10 : (q11EdgeS004G012082P07AtanDown ^ 2) = N3.frac (52395133632527027521) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7536397718267489102778083023914130716421497824360355219605779120059642244404481 : Int) * (52395133632527027521 : Int) * (((1 * 2 ^ 370 : Nat) : Int) : Int) = (394870565556496868067890013675503177889245923373303652643713034777068571572603780878820361742721601 : Int) * ((1 * 2 ^ 296 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G012082P07AtanP4 * (q11EdgeS004G012082P07AtanDown ^ 2)) = N3.frac (394870565556496868067890013675503177889245923373303652643713034777068571572603780878820361742721601) (((1 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (394870565556496868067890013675503177889245923373303652643713034777068571572603780878820361742721601 : Int) * ((1 * 2 ^ 370 : Nat) : Int) = (394870565556496868067890013675503177889245923373303652643713034777068571572603780878820361742721601 : Int) * ((1 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G012082P07AtanP4 * (q11EdgeS004G012082P07AtanDown ^ 2)) = q11EdgeS004G012082P07AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G012082P07AtanDown ^ 2) 4 q11EdgeS004G012082P07AtanP4 q11EdgeS004G012082P07AtanP5 q11EdgeS004G012082P07AtanP4_exact hBridge19
private theorem root158SharedFracBridge_12409eafd9f7cbd9 : q11EdgeS004G012082P07AtanP6 = N3.frac (20689296049884177503487679444628380623955764389126068393135842723437832313727876726257159694184270584421574637168181121) (((1 * 2 ^ 444 : Nat) : Int)) := by simp only [q11EdgeS004G012082P07AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G012082P07AtanP6_exact : (q11EdgeS004G012082P07AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G012082P07AtanP6 := by
  have hBridge1 : q11EdgeS004G012082P07AtanP6 = N3.frac (20689296049884177503487679444628380623955764389126068393135842723437832313727876726257159694184270584421574637168181121) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_12409eafd9f7cbd9
  have hBridge2 : q11EdgeS004G012082P07AtanP5 = N3.frac (394870565556496868067890013675503177889245923373303652643713034777068571572603780878820361742721601) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_8a3cd9a5199b0a26
  have hBridge3 : q11EdgeS004G012082P07AtanDown = N3.frac (-7238448289) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-7238448289 : Int) * (-7238448289 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (52395133632527027521 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS004G012082P07AtanDown * q11EdgeS004G012082P07AtanDown) = N3.frac (52395133632527027521) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G012082P07AtanDown ^ 2) = (q11EdgeS004G012082P07AtanDown * q11EdgeS004G012082P07AtanDown) := pow_two q11EdgeS004G012082P07AtanDown
  have hBridge10 : (q11EdgeS004G012082P07AtanDown ^ 2) = N3.frac (52395133632527027521) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (394870565556496868067890013675503177889245923373303652643713034777068571572603780878820361742721601 : Int) * (52395133632527027521 : Int) * (((1 * 2 ^ 444 : Nat) : Int) : Int) = (20689296049884177503487679444628380623955764389126068393135842723437832313727876726257159694184270584421574637168181121 : Int) * ((1 * 2 ^ 370 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G012082P07AtanP5 * (q11EdgeS004G012082P07AtanDown ^ 2)) = N3.frac (20689296049884177503487679444628380623955764389126068393135842723437832313727876726257159694184270584421574637168181121) (((1 * 2 ^ 444 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (20689296049884177503487679444628380623955764389126068393135842723437832313727876726257159694184270584421574637168181121 : Int) * ((1 * 2 ^ 444 : Nat) : Int) = (20689296049884177503487679444628380623955764389126068393135842723437832313727876726257159694184270584421574637168181121 : Int) * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G012082P07AtanP5 * (q11EdgeS004G012082P07AtanDown ^ 2)) = q11EdgeS004G012082P07AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G012082P07AtanDown ^ 2) 5 q11EdgeS004G012082P07AtanP5 q11EdgeS004G012082P07AtanP6 q11EdgeS004G012082P07AtanP5_exact hBridge19
def q11EdgeS004G012082P07AtanSeries : QI := ⟨((-14798206350790551780813822062260851307681171792059883071080594367068965435978054376236592505275893595022538218815025135420447518254008482334146806441 : Rat) / (45045 * 2 ^ 481)), ((-14798206350534765974738928411717463652651028848100222587761541257939616964883999098140673542833958919315835548584528234584959841547062532716956761431 : Rat) / (45045 * 2 ^ 481))⟩
def q11EdgeS004G012082P07AtanShifted : QI := ⟨((15848061451265322269102350896472372032602449401667124378931821105925156425970868387763185280328315737487043048560291684651266332258560472263128650431056413772511143 : Rat) / (4295825958251953125 * 2 ^ 481)), ((15848061451289715904504661456454801097844769561425856872885902099177151104666066134859110487694515932839915996926026442314733404262084630004087908809938543596505177 : Rat) / (4295825958251953125 * 2 ^ 481))⟩
def q11EdgeS004G012082P07AtanPositive : QI := ⟨((26282230568103260694638648389413330384374831921389060522354329184560619530285930868892867316982432632565333296759917214304885183348030898886774737372811168107231143 : Rat) / (4295825958251953125 * 2 ^ 481)), ((26282230568127654330175063833971587877945269496781979929076245416590102560317083973775280933367279394650917263127680433272916163082004505526359802621651737578539097 : Rat) / (4295825958251953125 * 2 ^ 481))⟩
def q11EdgeS004G012082P07AtanValue : QI := ⟨((1077426008937 : Rat) / 1099511627776), ((1077426008939 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_d3a2276e69cd4c35 : q11EdgeS004G012082P07AtanSeries.lo = N3.frac (-14798206350790551780813822062260851307681171792059883071080594367068965435978054376236592505275893595022538218815025135420447518254008482334146806441) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS004G012082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1543a7df0fc3507d : q11EdgeS004G012082P07AtanSeries.hi = N3.frac (-14798206350534765974738928411717463652651028848100222587761541257939616964883999098140673542833958919315835548584528234584959841547062532716956761431) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS004G012082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G012082P07AtanSeries_exact : atser q11EdgeS004G012082P07AtanRatio = q11EdgeS004G012082P07AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G012082P07AtanRatio q11EdgeS004G012082P07AtanDown q11EdgeS004G012082P07AtanUp q11EdgeS004G012082P07AtanH0 q11EdgeS004G012082P07AtanP6 q11EdgeS004G012082P07AtanSeries
    q11EdgeS004G012082P07AtanDown_exact q11EdgeS004G012082P07AtanUp_exact q11EdgeS004G012082P07AtanH0_exact q11EdgeS004G012082P07AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G012082P07AtanDown = N3.frac (-7238448289) (137438953472) := rfl
  have hBridge5 : q11EdgeS004G012082P07AtanUp = N3.frac (-57907586311) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G012082P07AtanH0 = N3.frac (8325313020070187010440439490391516655070634766132857931407691601285094312327759882236890427619380934081244119685637) (((3465 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_e027b73f51b1245d
  have hBridge7 : q11EdgeS004G012082P07AtanP6 = N3.frac (20689296049884177503487679444628380623955764389126068393135842723437832313727876726257159694184270584421574637168181121) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_12409eafd9f7cbd9
  have hInt8 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-7238448289 : Int) * 1 < (0 : Int) * 137438953472 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7238448288 rfl
  have hBridge11 : q11EdgeS004G012082P07AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-7238448289 : Int) * (8325313020070187010440439490391516655070634766132857931407691601285094312327759882236890427619380934081244119685637 : Int) * (((3465 * 2 ^ 407 : Nat) : Int) : Int) = (-60262347785516467825632624365632505672011039397058300640278084632761761126272505126780461008481986265539603285129810360525093 : Int) * 137438953472 * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G012082P07AtanDown * q11EdgeS004G012082P07AtanH0) = N3.frac (-60262347785516467825632624365632505672011039397058300640278084632761761126272505126780461008481986265539603285129810360525093) (((3465 * 2 ^ 407 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS004G012082P07AtanDown) = N3.frac (7238448289) (137438953472) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-7238448289) (137438953472))
  have hInt18 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (7238448289 : Int) * (20689296049884177503487679444628380623955764389126068393135842723437832313727876726257159694184270584421574637168181121 : Int) * (((1 * 2 ^ 481 : Nat) : Int) : Int) = (149758399592898583298292684808550771968313355154156719965591120106041677509172460500779058962367896662519376987095816440544551969 : Int) * 137438953472 * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS004G012082P07AtanDown) * q11EdgeS004G012082P07AtanP6) = N3.frac (149758399592898583298292684808550771968313355154156719965591120106041677509172460500779058962367896662519376987095816440544551969) (((1 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (149758399592898583298292684808550771968313355154156719965591120106041677509172460500779058962367896662519376987095816440544551969 : Int) * 1 * (((13 * 2 ^ 481 : Nat) : Int) : Int) = (149758399592898583298292684808550771968313355154156719965591120106041677509172460500779058962367896662519376987095816440544551969 : Int) * ((1 * 2 ^ 481 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS004G012082P07AtanDown) * q11EdgeS004G012082P07AtanP6) / (13 : Rat)) = N3.frac (149758399592898583298292684808550771968313355154156719965591120106041677509172460500779058962367896662519376987095816440544551969) (((13 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-60262347785516467825632624365632505672011039397058300640278084632761761126272505126780461008481986265539603285129810360525093 : Int) * ((13 * 2 ^ 481 : Nat) : Int) - (149758399592898583298292684808550771968313355154156719965591120106041677509172460500779058962367896662519376987095816440544551969 : Int) * ((3465 * 2 ^ 407 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (-14798206350790551780813822062260851307681171792059883071080594367068965435978054376236592505275893595022538218815025135420447518254008482334146806441 : Int) * ((3465 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS004G012082P07AtanDown * q11EdgeS004G012082P07AtanH0) - (((-q11EdgeS004G012082P07AtanDown) * q11EdgeS004G012082P07AtanP6) / (13 : Rat))) = N3.frac (-14798206350790551780813822062260851307681171792059883071080594367068965435978054376236592505275893595022538218815025135420447518254008482334146806441) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-60262347785516467825632624365632505672011039397058300640278084632761761126272505126780461008481986265539603285129810360525093 : Int) * ((13 * 2 ^ 481 : Nat) : Int) + (149758399592898583298292684808550771968313355154156719965591120106041677509172460500779058962367896662519376987095816440544551969 : Int) * ((3465 * 2 ^ 407 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (-14798206350790550742988112883473669050512866068803033330669043148762896074431592041367767366710742324623659609605501264161164997680000549360401661271 : Int) * ((3465 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS004G012082P07AtanDown * q11EdgeS004G012082P07AtanH0) + (((-q11EdgeS004G012082P07AtanDown) * q11EdgeS004G012082P07AtanP6) / (13 : Rat))) = N3.frac (-14798206350790550742988112883473669050512866068803033330669043148762896074431592041367767366710742324623659609605501264161164997680000549360401661271) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-57907586311 : Int) * 137438953472 - (-7238448289 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge44 : (q11EdgeS004G012082P07AtanUp - q11EdgeS004G012082P07AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-14798206350790550742988112883473669050512866068803033330669043148762896074431592041367767366710742324623659609605501264161164997680000549360401661271 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 481 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (-14798206350534765974738928411717463652651028848100222587761541257939616964883999098140673542833958919315835548584528234584959841547062532716956761431 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS004G012082P07AtanDown * q11EdgeS004G012082P07AtanH0) + (((-q11EdgeS004G012082P07AtanDown) * q11EdgeS004G012082P07AtanP6) / (13 : Rat))) + (q11EdgeS004G012082P07AtanUp - q11EdgeS004G012082P07AtanDown)) = N3.frac (-14798206350534765974738928411717463652651028848100222587761541257939616964883999098140673542833958919315835548584528234584959841547062532716956761431) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS004G012082P07AtanSeries.lo = N3.frac (-14798206350790551780813822062260851307681171792059883071080594367068965435978054376236592505275893595022538218815025135420447518254008482334146806441) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_d3a2276e69cd4c35
  have hBridge53 : q11EdgeS004G012082P07AtanSeries.hi = N3.frac (-14798206350534765974738928411717463652651028848100222587761541257939616964883999098140673542833958919315835548584528234584959841547062532716956761431) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_1543a7df0fc3507d
  have hInt54 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-14798206350790551780813822062260851307681171792059883071080594367068965435978054376236592505275893595022538218815025135420447518254008482334146806441 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (-14798206350790551780813822062260851307681171792059883071080594367068965435978054376236592505275893595022538218815025135420447518254008482334146806441 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS004G012082P07AtanDown * q11EdgeS004G012082P07AtanH0) - (((-q11EdgeS004G012082P07AtanDown) * q11EdgeS004G012082P07AtanP6) / (13 : Rat))) = q11EdgeS004G012082P07AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-14798206350534765974738928411717463652651028848100222587761541257939616964883999098140673542833958919315835548584528234584959841547062532716956761431 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (-14798206350534765974738928411717463652651028848100222587761541257939616964883999098140673542833958919315835548584528234584959841547062532716956761431 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS004G012082P07AtanDown * q11EdgeS004G012082P07AtanH0) + (((-q11EdgeS004G012082P07AtanDown) * q11EdgeS004G012082P07AtanP6) / (13 : Rat))) + (q11EdgeS004G012082P07AtanUp - q11EdgeS004G012082P07AtanDown)) = q11EdgeS004G012082P07AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_06445f8efd2db4b8 : q11EdgeS004G012082P07AtanShifted.lo = N3.frac (15848061451265322269102350896472372032602449401667124378931821105925156425970868387763185280328315737487043048560291684651266332258560472263128650431056413772511143) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS004G012082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_067a162416e82dda : q11EdgeS004G012082P07AtanShifted.hi = N3.frac (15848061451289715904504661456454801097844769561425856872885902099177151104666066134859110487694515932839915996926026442314733404262084630004087908809938543596505177) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS004G012082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G012082P07AtanShifted_exact : atanS q11EdgeS004G012082P07AtanReduced = q11EdgeS004G012082P07AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G012082P07AtanReduced q11EdgeS004G012082P07AtanRatio q11EdgeS004G012082P07AtanIndex q11EdgeS004G012082P07AtanSeries q11EdgeS004G012082P07AtanShifted
    q11EdgeS004G012082P07AtanIndex_exact q11EdgeS004G012082P07AtanRatio_exact q11EdgeS004G012082P07AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G012082P07AtanSeries.lo = N3.frac (-14798206350790551780813822062260851307681171792059883071080594367068965435978054376236592505275893595022538218815025135420447518254008482334146806441) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_d3a2276e69cd4c35
  have hBridge9 : q11EdgeS004G012082P07AtanSeries.hi = N3.frac (-14798206350534765974738928411717463652651028848100222587761541257939616964883999098140673542833958919315835548584528234584959841547062532716956761431) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_1543a7df0fc3507d
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((643501108793284386802 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) + (-14798206350790551780813822062260851307681171792059883071080594367068965435978054376236592505275893595022538218815025135420447518254008482334146806441 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) = (15848061451265322269102350896472372032602449401667124378931821105925156425970868387763185280328315737487043048560291684651266332258560472263128650431056413772511143 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS004G012082P07AtanSeries.lo) = N3.frac (15848061451265322269102350896472372032602449401667124378931821105925156425970868387763185280328315737487043048560291684651266332258560472263128650431056413772511143) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((643501108793284386803 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) + (-14798206350534765974738928411717463652651028848100222587761541257939616964883999098140673542833958919315835548584528234584959841547062532716956761431 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) = (15848061451289715904504661456454801097844769561425856872885902099177151104666066134859110487694515932839915996926026442314733404262084630004087908809938543596505177 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS004G012082P07AtanSeries.hi) = N3.frac (15848061451289715904504661456454801097844769561425856872885902099177151104666066134859110487694515932839915996926026442314733404262084630004087908809938543596505177) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G012082P07AtanShifted.lo = N3.frac (15848061451265322269102350896472372032602449401667124378931821105925156425970868387763185280328315737487043048560291684651266332258560472263128650431056413772511143) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_06445f8efd2db4b8
  have hBridge21 : q11EdgeS004G012082P07AtanShifted.hi = N3.frac (15848061451289715904504661456454801097844769561425856872885902099177151104666066134859110487694515932839915996926026442314733404262084630004087908809938543596505177) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_067a162416e82dda
  have hInt22 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (15848061451265322269102350896472372032602449401667124378931821105925156425970868387763185280328315737487043048560291684651266332258560472263128650431056413772511143 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) = (15848061451265322269102350896472372032602449401667124378931821105925156425970868387763185280328315737487043048560291684651266332258560472263128650431056413772511143 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS004G012082P07AtanSeries.lo) = q11EdgeS004G012082P07AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (15848061451289715904504661456454801097844769561425856872885902099177151104666066134859110487694515932839915996926026442314733404262084630004087908809938543596505177 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) = (15848061451289715904504661456454801097844769561425856872885902099177151104666066134859110487694515932839915996926026442314733404262084630004087908809938543596505177 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS004G012082P07AtanSeries.hi) = q11EdgeS004G012082P07AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G012082P07AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_15868ebef7f9e395 : q11EdgeS004G012082P07AtanPositive.lo = N3.frac (26282230568103260694638648389413330384374831921389060522354329184560619530285930868892867316982432632565333296759917214304885183348030898886774737372811168107231143) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS004G012082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c0629038c41dfcd0 : q11EdgeS004G012082P07AtanPositive.hi = N3.frac (26282230568127654330175063833971587877945269496781979929076245416590102560317083973775280933367279394650917263127680433272916163082004505526359802621651737578539097) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS004G012082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G012082P07AtanPositive_exact : atanP q11EdgeS004G012082P07AtanMagnitude = q11EdgeS004G012082P07AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G012082P07AtanMagnitude q11EdgeS004G012082P07AtanReduced q11EdgeS004G012082P07AtanShifted q11EdgeS004G012082P07AtanPositive
    q11EdgeS004G012082P07AtanReduced_exact q11EdgeS004G012082P07AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G012082P07AtanMagnitude = N3.frac (712091733672887479187) (477696322918750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (477696322918750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 477696322918749999999 rfl
  have hInt7 : (1 : Int) * 477696322918750000000 < (712091733672887479187 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 234395410754137479186 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G012082P07AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G012082P07AtanShifted.lo = N3.frac (15848061451265322269102350896472372032602449401667124378931821105925156425970868387763185280328315737487043048560291684651266332258560472263128650431056413772511143) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_06445f8efd2db4b8
  have hBridge24 : q11EdgeS004G012082P07AtanShifted.hi = N3.frac (15848061451289715904504661456454801097844769561425856872885902099177151104666066134859110487694515932839915996926026442314733404262084630004087908809938543596505177) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_067a162416e82dda
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) - (15848061451289715904504661456454801097844769561425856872885902099177151104666066134859110487694515932839915996926026442314733404262084630004087908809938543596505177 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) = (26282230568103260694638648389413330384374831921389060522354329184560619530285930868892867316982432632565333296759917214304885183348030898886774737372811168107231143 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G012082P07AtanShifted.hi) = N3.frac (26282230568103260694638648389413330384374831921389060522354329184560619530285930868892867316982432632565333296759917214304885183348030898886774737372811168107231143) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) - (15848061451265322269102350896472372032602449401667124378931821105925156425970868387763185280328315737487043048560291684651266332258560472263128650431056413772511143 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) = (26282230568127654330175063833971587877945269496781979929076245416590102560317083973775280933367279394650917263127680433272916163082004505526359802621651737578539097 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G012082P07AtanShifted.lo) = N3.frac (26282230568127654330175063833971587877945269496781979929076245416590102560317083973775280933367279394650917263127680433272916163082004505526359802621651737578539097) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G012082P07AtanPositive.lo = N3.frac (26282230568103260694638648389413330384374831921389060522354329184560619530285930868892867316982432632565333296759917214304885183348030898886774737372811168107231143) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_15868ebef7f9e395
  have hBridge46 : q11EdgeS004G012082P07AtanPositive.hi = N3.frac (26282230568127654330175063833971587877945269496781979929076245416590102560317083973775280933367279394650917263127680433272916163082004505526359802621651737578539097) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_c0629038c41dfcd0
  have hInt47 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (26282230568103260694638648389413330384374831921389060522354329184560619530285930868892867316982432632565333296759917214304885183348030898886774737372811168107231143 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) = (26282230568103260694638648389413330384374831921389060522354329184560619530285930868892867316982432632565333296759917214304885183348030898886774737372811168107231143 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G012082P07AtanShifted.hi) = q11EdgeS004G012082P07AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (26282230568127654330175063833971587877945269496781979929076245416590102560317083973775280933367279394650917263127680433272916163082004505526359802621651737578539097 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) = (26282230568127654330175063833971587877945269496781979929076245416590102560317083973775280933367279394650917263127680433272916163082004505526359802621651737578539097 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G012082P07AtanShifted.lo) = q11EdgeS004G012082P07AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G012082P07AtanValue_exact : atanI q11EdgeS004G012082P07AtanArgument = q11EdgeS004G012082P07AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G012082P07AtanArgument q11EdgeS004G012082P07AtanMagnitude q11EdgeS004G012082P07AtanPositive q11EdgeS004G012082P07AtanValue
    q11EdgeS004G012082P07AtanMagnitude_exact q11EdgeS004G012082P07AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G012082P07AtanArgument = N3.frac (712091733672887479187) (477696322918750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (477696322918750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 477696322918749999999 rfl
  have hInt7 : (0 : Int) * 477696322918750000000 ≤ (712091733672887479187 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 712091733672887479187 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G012082P07AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G012082P07AtanPositive.lo = N3.frac (26282230568103260694638648389413330384374831921389060522354329184560619530285930868892867316982432632565333296759917214304885183348030898886774737372811168107231143) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_15868ebef7f9e395
  have hBridge10 : q11EdgeS004G012082P07AtanPositive.hi = N3.frac (26282230568127654330175063833971587877945269496781979929076245416590102560317083973775280933367279394650917263127680433272916163082004505526359802621651737578539097) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_c0629038c41dfcd0
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1077426008937 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) ≤ (26282230568103260694638648389413330384374831921389060522354329184560619530285930868892867316982432632565333296759917214304885183348030898886774737372811168107231143 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 20986656409641041671409176892033325769352929751902675977170884457458938727348952232967305496284213933494779755861060353642104706257618214513901210653690956211027968 rfl
  have hInt13 : (26282230568103260694638648389413330384374831921389060522354329184560619530285930868892867316982432632565333296759917214304885183348030898886774737372811168107231143 : Int) * 1099511627776 < ((1077426008937 : Int)+1) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 5834320505524643994214306234804056784214118003594994290020187099838743076380361113574898104121478327418001790228829426083056667734069714948882789346309043788972031 rfl
  have hBridge14 : (rdn q11EdgeS004G012082P07AtanPositive.lo) = N3.frac (1077426008937) 1099511627776 := root129_rdn_cert (1077426008937 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1077426008939 : Int)-1) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) < (26282230568127654330175063833971587877945269496781979929076245416590102560317083973775280933367279394650917263127680433272916163082004505526359802621651737578539097 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 20986765410493980376222071782977615848649421665999318162633207273483099263158687313434789736921949157127773349452432006814331017177626734022982246758311186527158271 rfl
  have hInt17 : (26282230568127654330175063833971587877945269496781979929076245416590102560317083973775280933367279394650917263127680433272916163082004505526359802621651737578539097 : Int) * 1099511627776 ≤ (1077426008939 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 5834211504671705289401411343859766704917626089498352104557864283814582540570626033107413863483743103785008196637457772910830356814061195439801753241688813472841728 rfl
  have hBridge18 : (rup q11EdgeS004G012082P07AtanPositive.hi) = N3.frac (1077426008939) 1099511627776 := root129_rup_cert (1077426008939 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G012082P07AtanValue.lo = N3.frac (1077426008937) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G012082P07AtanValue.hi = N3.frac (1077426008939) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1077426008937 : Int) * 1099511627776 = (1077426008937 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G012082P07AtanPositive.lo) = q11EdgeS004G012082P07AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1077426008939 : Int) * 1099511627776 = (1077426008939 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G012082P07AtanPositive.hi) = q11EdgeS004G012082P07AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G012082P07 : EV := ⟨⟨((-148800526311 : Rat) / 1099511627776), ((-18600065787 : Rat) / 137438953472)⟩, ⟨((463171866187 : Rat) / 2199023255552), ((115792966553 : Rat) / 549755813888)⟩, ⟨((1077426008937 : Rat) / 1099511627776), ((1077426008939 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G012082P07AtU_exact : edge q11EdgeS004G012082P07U q11EdgeS004G012082Y = q11EdgeS004G012082P07 := by
  refine q11Edge082_exact q11EdgeS004G012082P07U q11EdgeS004G012082Y q11EdgeS004G012082P07LogArgument q11EdgeS004G012082P07AtanArgument q11EdgeS004G012082P07LogValue q11EdgeS004G012082P07AtanValue q11EdgeS004G012082P07
    q11EdgeS004G012082P07LogArgument_exact q11EdgeS004G012082P07AtanArgument_exact q11EdgeS004G012082P07LogValue_exact q11EdgeS004G012082P07AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G012082P07U = N3.frac (712091733672887479187) (694623013117246330625) := rfl
  have hBridge5 : q11EdgeS004G012082Y = N3.frac (764314116670000000) (1111396820987594129) := rfl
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
  have hInt17 : 0 < (694623013117246330625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 694623013117246330624 rfl
  have hInt18 : (0 : Int) * 694623013117246330625 ≤ (712091733672887479187 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 712091733672887479187 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G012082P07U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1111396820987594129 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1111396820987594128 rfl
  have hInt22 : (0 : Int) * 1111396820987594129 ≤ (764314116670000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 764314116670000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G012082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G012082P07LogValue.lo = N3.frac (463171866187) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G012082P07LogValue.hi = N3.frac (115792966553) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (463171866187 : Int) * (2199023255552 : Int) = (463171866187 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G012082P07LogValue.lo) = N3.frac (463171866187) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (115792966553 : Int) * (549755813888 : Int) = (115792966553 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G012082P07LogValue.hi) = N3.frac (115792966553) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G012082P07AtanValue.lo = N3.frac (1077426008937) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G012082P07AtanValue.hi = N3.frac (1077426008939) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((463171866187 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1735851389365 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G012082P07LogValue.lo) - (1 : Rat)) = N3.frac (-1735851389365) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (694623013117246330625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (305498431937285325169702731776000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (712091733672887479187 : Int) * (-1735851389365 : Int) * (305498431937285325169702731776000 : Int) = (-247217085050282657035613294129251 : Int) * 694623013117246330625 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G012082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G012082P07LogValue.lo) - (1 : Rat))) = N3.frac (-247217085050282657035613294129251) (305498431937285325169702731776000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1111396820987594129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (9546825998040166411553210368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (764314116670000000 : Int) * (1077426008937 : Int) * (9546825998040166411553210368 : Int) = (6433530533577864692810859375 : Int) * 1111396820987594129 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G012082Y * q11EdgeS004G012082P07AtanValue.lo) = N3.frac (6433530533577864692810859375) (9546825998040166411553210368) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (305498431937285325169702731776000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (9546825998040166411553210368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (305498431937285325169702731776000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-247217085050282657035613294129251 : Int) * 9546825998040166411553210368 + (6433530533577864692810859375 : Int) * 305498431937285325169702731776000) * (305498431937285325169702731776000 : Int) = (-41344107975790986865665794129251 : Int) * 305498431937285325169702731776000 * 9546825998040166411553210368 := rfl
  have hBridge57 : ((q11EdgeS004G012082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G012082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS004G012082Y * q11EdgeS004G012082P07AtanValue.lo)) = N3.frac (-41344107975790986865665794129251) (305498431937285325169702731776000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((115792966553 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-433962847335 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G012082P07LogValue.hi) - (1 : Rat)) = N3.frac (-433962847335) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (694623013117246330625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (76374607984321331292425682944000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (712091733672887479187 : Int) * (-433962847335 : Int) * (76374607984321331292425682944000 : Int) = (-61804271261680549591812214183329 : Int) * 694623013117246330625 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS004G012082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G012082P07LogValue.hi) - (1 : Rat))) = N3.frac (-61804271261680549591812214183329) (76374607984321331292425682944000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1111396820987594129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (9546825998040166411553210368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (764314116670000000 : Int) * (1077426008939 : Int) * (9546825998040166411553210368 : Int) = (6433530533589807100883828125 : Int) * 1111396820987594129 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G012082Y * q11EdgeS004G012082P07AtanValue.hi) = N3.frac (6433530533589807100883828125) (9546825998040166411553210368) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (76374607984321331292425682944000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (9546825998040166411553210368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (76374607984321331292425682944000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-61804271261680549591812214183329 : Int) * 9546825998040166411553210368 + (6433530533589807100883828125 : Int) * 76374607984321331292425682944000) * (76374607984321331292425682944000 : Int) = (-10336026992962092784741589183329 : Int) * 76374607984321331292425682944000 * 9546825998040166411553210368 := rfl
  have hBridge77 : ((q11EdgeS004G012082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G012082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS004G012082Y * q11EdgeS004G012082P07AtanValue.hi)) = N3.frac (-10336026992962092784741589183329) (76374607984321331292425682944000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (305498431937285325169702731776000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-148800526311 : Int) * 305498431937285325169702731776000 ≤ (-41344107975790986865665794129251 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 44615360010908330626792212660224 rfl
  have hInt80 : (-41344107975790986865665794129251 : Int) * 1099511627776 < ((-148800526311 : Int)+1) * 305498431937285325169702731776000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 260883071926376994542910519115775 rfl
  have hBridge81 : (rdn ((q11EdgeS004G012082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G012082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS004G012082Y * q11EdgeS004G012082P07AtanValue.lo))) = N3.frac (-148800526311) 1099511627776 := root129_rdn_cert (-148800526311 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (76374607984321331292425682944000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-148800526296 : Int)-1) * 76374607984321331292425682944000 < (-10336026992962092784741589183329 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25647287061867333339713105821695 rfl
  have hInt84 : (-10336026992962092784741589183329 : Int) * 1099511627776 ≤ (-148800526296 : Int) * 76374607984321331292425682944000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 50727320922453997952712577122304 rfl
  have hBridge85 : (rup ((q11EdgeS004G012082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G012082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS004G012082Y * q11EdgeS004G012082P07AtanValue.hi))) = N3.frac (-148800526296) 1099511627776 := root129_rup_cert (-148800526296 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G012082P07.g.lo = N3.frac (-148800526311) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-148800526311 : Int) * 1099511627776 = (-148800526311 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G012082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G012082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS004G012082Y * q11EdgeS004G012082P07AtanValue.lo))) = q11EdgeS004G012082P07.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G012082P07.g.hi = N3.frac (-18600065787) (137438953472) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-148800526296 : Int) * 137438953472 = (-18600065787 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G012082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G012082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS004G012082Y * q11EdgeS004G012082P07AtanValue.hi))) = q11EdgeS004G012082P07.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G012082P07.l.lo = N3.frac (463171866187) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (463171866187 : Int) * 2199023255552 = (463171866187 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G012082P07LogValue.lo) = q11EdgeS004G012082P07.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G012082P07.l.hi = N3.frac (115792966553) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (115792966553 : Int) * 549755813888 = (115792966553 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G012082P07LogValue.hi) = q11EdgeS004G012082P07.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G012082P07.a.lo = N3.frac (1077426008937) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1077426008937 : Int) * 1099511627776 = (1077426008937 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G012082P07AtanValue.lo = q11EdgeS004G012082P07.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G012082P07.a.hi = N3.frac (1077426008939) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1077426008939 : Int) * 1099511627776 = (1077426008939 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G012082P07AtanValue.hi = q11EdgeS004G012082P07.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G012082P07_exact : edge (q11EdgeS004G012082X - pinnedEdge 7) q11EdgeS004G012082Y = q11EdgeS004G012082P07 := by
  rw [q11EdgeS004G012082P07U_exact]
  exact q11EdgeS004G012082P07AtU_exact

end Li2Lean.P0.Q11Data
end
