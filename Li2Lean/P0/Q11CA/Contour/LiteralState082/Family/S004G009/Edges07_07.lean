/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G009.Coordinates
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
def q11EdgeS004G009082P07U : Rat := ((11290329024420297443 : Rat) / 10724959104908800625)
def q11EdgeS004G009082P07LogArgument : Rat := ((176600865217482242422454710267092338249 : Rat) / 115024747801966181890455198576000390625)
def q11EdgeS004G009082P07AtanArgument : Rat := ((11290329024420297443 : Rat) / 7009232178906250000)
theorem q11EdgeS004G009082P07U_exact : q11EdgeS004G009082X - pinnedEdge 7 = q11EdgeS004G009082P07U := by
  have hBridge1 : q11EdgeS004G009082X = N3.frac (186847264139541585169) (85799672839270405000) := rfl
  have hBridge2 : pinnedEdge 7 = N3.frac (36) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (85799672839270405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (10724959104908800625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((186847264139541585169 : Int) * 32 - (36 : Int) * 85799672839270405000) * (10724959104908800625 : Int) = (11290329024420297443 : Int) * 85799672839270405000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G009082X - pinnedEdge 7) = N3.frac (11290329024420297443) (10724959104908800625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G009082P07U = N3.frac (11290329024420297443) (10724959104908800625) := rfl
  have hInt9 : (10724959104908800625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (10724959104908800625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (11290329024420297443 : Int) * 10724959104908800625 = (11290329024420297443 : Int) * 10724959104908800625 := rfl
  have hBridge12 : (q11EdgeS004G009082X - pinnedEdge 7) = q11EdgeS004G009082P07U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G009082P07LogArgument_exact : q11EdgeS004G009082P07U ^ 2 + q11EdgeS004G009082Y ^ 2 = q11EdgeS004G009082P07LogArgument := by
  have hBridge1 : q11EdgeS004G009082P07U = N3.frac (11290329024420297443) (10724959104908800625) := rfl
  have hInt2 : (10724959104908800625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (10724959104908800625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (115024747801966181890455198576000390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (11290329024420297443 : Int) * (11290329024420297443 : Int) * (115024747801966181890455198576000390625 : Int) = (127471529479667385415008421204592338249 : Int) * 10724959104908800625 * 10724959104908800625 := rfl
  have hBridge6 : (q11EdgeS004G009082P07U * q11EdgeS004G009082P07U) = N3.frac (127471529479667385415008421204592338249) (115024747801966181890455198576000390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G009082P07U ^ 2) = (q11EdgeS004G009082P07U * q11EdgeS004G009082P07U) := pow_two q11EdgeS004G009082P07U
  have hBridge8 : (q11EdgeS004G009082P07U ^ 2) = N3.frac (127471529479667385415008421204592338249) (115024747801966181890455198576000390625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G009082Y = N3.frac (11214771486250000) (17159934567854081) := rfl
  have hInt10 : (17159934567854081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (17159934567854081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (294463354373033425639565308354561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11214771486250000 : Int) * (11214771486250000 : Int) * (294463354373033425639565308354561 : Int) = (125771099488806033939062500000000 : Int) * 17159934567854081 * 17159934567854081 := rfl
  have hBridge14 : (q11EdgeS004G009082Y * q11EdgeS004G009082Y) = N3.frac (125771099488806033939062500000000) (294463354373033425639565308354561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G009082Y ^ 2) = (q11EdgeS004G009082Y * q11EdgeS004G009082Y) := pow_two q11EdgeS004G009082Y
  have hBridge16 : (q11EdgeS004G009082Y ^ 2) = N3.frac (125771099488806033939062500000000) (294463354373033425639565308354561) := hBridge15.trans hBridge14
  have hInt17 : (115024747801966181890455198576000390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (294463354373033425639565308354561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (115024747801966181890455198576000390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((127471529479667385415008421204592338249 : Int) * 294463354373033425639565308354561 + (125771099488806033939062500000000 : Int) * 115024747801966181890455198576000390625) * (115024747801966181890455198576000390625 : Int) = (176600865217482242422454710267092338249 : Int) * 115024747801966181890455198576000390625 * 294463354373033425639565308354561 := rfl
  have hBridge21 : ((q11EdgeS004G009082P07U ^ 2) + (q11EdgeS004G009082Y ^ 2)) = N3.frac (176600865217482242422454710267092338249) (115024747801966181890455198576000390625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G009082P07LogArgument = N3.frac (176600865217482242422454710267092338249) (115024747801966181890455198576000390625) := rfl
  have hInt23 : (115024747801966181890455198576000390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (115024747801966181890455198576000390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (176600865217482242422454710267092338249 : Int) * 115024747801966181890455198576000390625 = (176600865217482242422454710267092338249 : Int) * 115024747801966181890455198576000390625 := rfl
  have hBridge26 : ((q11EdgeS004G009082P07U ^ 2) + (q11EdgeS004G009082Y ^ 2)) = q11EdgeS004G009082P07LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G009082P07AtanArgument_exact : q11EdgeS004G009082P07U / q11EdgeS004G009082Y = q11EdgeS004G009082P07AtanArgument := by
  have hBridge1 : q11EdgeS004G009082P07U = N3.frac (11290329024420297443) (10724959104908800625) := rfl
  have hBridge2 : q11EdgeS004G009082Y = N3.frac (11214771486250000) (17159934567854081) := rfl
  have hInt3 : (10724959104908800625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (17159934567854081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (7009232178906250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (11214771486250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (11290329024420297443 : Int) * 17159934567854081 * (7009232178906250000 : Int) = (11290329024420297443 : Int) * 10724959104908800625 * (11214771486250000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G009082P07U / q11EdgeS004G009082Y) = N3.frac (11290329024420297443) (7009232178906250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G009082P07AtanArgument = N3.frac (11290329024420297443) (7009232178906250000) := rfl
  have hInt10 : (7009232178906250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (7009232178906250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (11290329024420297443 : Int) * 7009232178906250000 = (11290329024420297443 : Int) * 7009232178906250000 := rfl
  have hBridge13 : (q11EdgeS004G009082P07U / q11EdgeS004G009082Y) = q11EdgeS004G009082P07AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G009082P07LogK : Int := 1
def q11EdgeS004G009082P07LogDown : Rat := ((844056207435 : Rat) / 1099511627776)
def q11EdgeS004G009082P07LogUp : Rat := ((211014051859 : Rat) / 274877906944)
def q11EdgeS004G009082P07LogY : Rat := ((-255455420341 : Rat) / 1943567835211)
theorem q11EdgeS004G009082P07LogK_exact : logRed q11EdgeS004G009082P07LogArgument = q11EdgeS004G009082P07LogK := by
  have hBridge1 : q11EdgeS004G009082P07LogArgument = N3.frac (176600865217482242422454710267092338249) (115024747801966181890455198576000390625) := rfl
  have hInt2 : (115024747801966181890455198576000390625 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (37422154623806170019297448942169599249 : Int) * 176600865217482242422454710267092338249 + (-57455330362859580132377554965147716312 : Int) * 115024747801966181890455198576000390625 = 1 := rfl
  have hBridge4 : q11EdgeS004G009082P07LogArgument.num = (176600865217482242422454710267092338249 : Int) ∧ q11EdgeS004G009082P07LogArgument.den = (115024747801966181890455198576000390625 : Nat) := N3.canonical hInt2 (37422154623806170019297448942169599249) (-57455330362859580132377554965147716312) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 127 ≤ 176600865217482242422454710267092338249 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (176600865217482242422454710267092338249 : Nat) < 2 ^ (127 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 176600865217482242422454710267092338249 = 127 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 126 ≤ 115024747801966181890455198576000390625 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (115024747801966181890455198576000390625 : Nat) < 2 ^ (126 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 115024747801966181890455198576000390625 = 126 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (115024747801966181890455198576000390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (230049495603932363780910397152000781250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (176600865217482242422454710267092338249 : Int) * 1 * (230049495603932363780910397152000781250 : Int) = (176600865217482242422454710267092338249 : Int) * 115024747801966181890455198576000390625 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS004G009082P07LogArgument / pow2z (1 : Int)) = N3.frac (176600865217482242422454710267092338249) (230049495603932363780910397152000781250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (230049495603932363780910397152000781250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 230049495603932363780910397152000781249 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (176600865217482242422454710267092338249 : Int) * 3 ≤ (4 : Int) * 230049495603932363780910397152000781250 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 390395386763282727856277457806726110253 rfl
  have hBridge42 : (q11EdgeS004G009082P07LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (230049495603932363780910397152000781250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 230049495603932363780910397152000781249 rfl
  have hInt45 : (2 : Int) * 230049495603932363780910397152000781250 ≤ (176600865217482242422454710267092338249 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 69703604444581999705543336497275452247 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G009082P07LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (127 : Int) - 126 = 1 := rfl
  have he : (Nat.log2 q11EdgeS004G009082P07LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G009082P07LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 176600865217482242422454710267092338249 : Int) - (Nat.log2 115024747801966181890455198576000390625 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G009082P07LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS004G009082P07LogDown_exact : rdn (q11EdgeS004G009082P07LogArgument / pow2z q11EdgeS004G009082P07LogK) = q11EdgeS004G009082P07LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G009082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G009082P07LogK]
  have hBridge8 : pow2z q11EdgeS004G009082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G009082P07LogArgument = N3.frac (176600865217482242422454710267092338249) (115024747801966181890455198576000390625) := rfl
  have hInt10 : (115024747801966181890455198576000390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (230049495603932363780910397152000781250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (176600865217482242422454710267092338249 : Int) * 1 * (230049495603932363780910397152000781250 : Int) = (176600865217482242422454710267092338249 : Int) * 115024747801966181890455198576000390625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G009082P07LogArgument / pow2z q11EdgeS004G009082P07LogK) = N3.frac (176600865217482242422454710267092338249) (230049495603932363780910397152000781250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (230049495603932363780910397152000781250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (844056207435 : Int) * 230049495603932363780910397152000781250 ≤ (176600865217482242422454710267092338249 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 134024773117832867731751910623917010474 rfl
  have hInt18 : (176600865217482242422454710267092338249 : Int) * 1099511627776 < ((844056207435 : Int)+1) * 230049495603932363780910397152000781250 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 96024722486099496049158486528083770775 rfl
  have hBridge19 : (rdn (q11EdgeS004G009082P07LogArgument / pow2z q11EdgeS004G009082P07LogK)) = N3.frac (844056207435) 1099511627776 := root129_rdn_cert (844056207435 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G009082P07LogDown = N3.frac (844056207435) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (844056207435 : Int) * 1099511627776 = (844056207435 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G009082P07LogArgument / pow2z q11EdgeS004G009082P07LogK)) = q11EdgeS004G009082P07LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G009082P07LogUp_exact : rup (q11EdgeS004G009082P07LogArgument / pow2z q11EdgeS004G009082P07LogK) = q11EdgeS004G009082P07LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G009082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G009082P07LogK]
  have hBridge8 : pow2z q11EdgeS004G009082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G009082P07LogArgument = N3.frac (176600865217482242422454710267092338249) (115024747801966181890455198576000390625) := rfl
  have hInt10 : (115024747801966181890455198576000390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (230049495603932363780910397152000781250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (176600865217482242422454710267092338249 : Int) * 1 * (230049495603932363780910397152000781250 : Int) = (176600865217482242422454710267092338249 : Int) * 115024747801966181890455198576000390625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G009082P07LogArgument / pow2z q11EdgeS004G009082P07LogK) = N3.frac (176600865217482242422454710267092338249) (230049495603932363780910397152000781250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (230049495603932363780910397152000781250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((844056207436 : Int)-1) * 230049495603932363780910397152000781250 < (176600865217482242422454710267092338249 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 134024773117832867731751910623917010473 rfl
  have hInt18 : (176600865217482242422454710267092338249 : Int) * 1099511627776 ≤ (844056207436 : Int) * 230049495603932363780910397152000781250 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 96024722486099496049158486528083770776 rfl
  have hBridge19 : (rup (q11EdgeS004G009082P07LogArgument / pow2z q11EdgeS004G009082P07LogK)) = N3.frac (844056207436) 1099511627776 := root129_rup_cert (844056207436 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G009082P07LogUp = N3.frac (211014051859) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (844056207436 : Int) * 274877906944 = (211014051859 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G009082P07LogArgument / pow2z q11EdgeS004G009082P07LogK)) = q11EdgeS004G009082P07LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G009082P07LogY_exact : logCoordinate q11EdgeS004G009082P07LogDown = q11EdgeS004G009082P07LogY := by
  have hBridge1 : q11EdgeS004G009082P07LogDown = N3.frac (844056207435) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((844056207435 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-255455420341 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G009082P07LogDown - (1 : Rat)) = N3.frac (-255455420341) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((844056207435 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1943567835211 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G009082P07LogDown + (1 : Rat)) = N3.frac (1943567835211) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1943567835211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1943567835211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-255455420341 : Int) * 1099511627776 * (1943567835211 : Int) = (-255455420341 : Int) * 1099511627776 * (1943567835211 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G009082P07LogDown - (1 : Rat)) / (q11EdgeS004G009082P07LogDown + (1 : Rat))) = N3.frac (-255455420341) (1943567835211) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G009082P07LogDown = ((q11EdgeS004G009082P07LogDown - (1 : Rat)) / (q11EdgeS004G009082P07LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G009082P07LogDown = N3.frac (-255455420341) (1943567835211) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G009082P07LogY = N3.frac (-255455420341) (1943567835211) := rfl
  have hInt23 : (1943567835211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1943567835211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-255455420341 : Int) * 1943567835211 = (-255455420341 : Int) * 1943567835211 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G009082P07LogDown = q11EdgeS004G009082P07LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G009082P07LogH0 : Rat := ((243684212638007972686890038847988055317229532158554852730970074580522242624738238619641570282880720467934875395796696022929188 : Rat) / 242274432729372277059622982814339587337051332035761322600953029143552911157226813361857130897134983430364675269267702888829315)
def q11EdgeS004G009082P07LogH1 : Rat := ((21603348553770698255857960956031049652416368589523549993545593506213660655929869757230129765250854633 : Rat) / 64136931631943531702189818927833428219331391339003198321507780085278844614031538223203673096936231515)
def q11EdgeS004G009082P07LogH2 : Rat := ((3438247559969499719639743471199610842995948372441508584036281346130313459488 : Rat) / 16978869593538793228392190540285374925074227745312821385850885930859024969715)
def q11EdgeS004G009082P07LogH3 : Rat := ((130172500105095701240032726916759852904598099276189 : Rat) / 898957918126587558146168588846720399043965888544783)
def q11EdgeS004G009082P07LogH4 : Rat := ((3830848406978988575869660 : Rat) / 33997103370600955662730689)
def q11EdgeS004G009082P07LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G009082P07LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G009082P07LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G009082P07LogP1 : Rat := ((65257471781596996556281 : Rat) / 3777455930066772851414521)
def q11EdgeS004G009082P07LogP2 : Rat := ((4258537623325928283811079476501133373200550961 : Rat) / 14269173303596627907082041092805085699110569659441)
def q11EdgeS004G009082P07LogP3 : Rat := ((277901398785060904642349931596013754566016668877904141639888845136041 : Rat) / 53901173312821565804419652508842460079600723000993083764605987082092142761)
def q11EdgeS004G009082P07LogP4 : Rat := ((18135142689282445847124836796034477315793848796458471548479825216453715560128863593958023521 : Rat) / 203609306768074703816475615643915645140734575679375232766691365350091570203274724518106898720432481)
def q11EdgeS004G009082P07LogP5 : Rat := ((1183453562301084278740575850579128753490838450002744260076522091533811833252537578314937998574374694021506198285401 : Rat) / 769125183267848498601977723220125674085877244557972452701438187757310829070561312259863907609952328350364048473865723456601)
def q11EdgeS004G009082P07LogP6 : Rat := ((77229187446693450446828095989338039621072707678411201636438307407156047838026453593253956310390436152837882321509938621098261743797153681 : Rat) / 2905336484498827770967147741286857817227831426351513827236604178610060170788890016602167919961237061446777952350838510599501014177740117092404703121)
theorem q11EdgeS004G009082P07LogH6_exact : hsum (q11EdgeS004G009082P07LogY ^ 2) 6 0 = q11EdgeS004G009082P07LogH6 := by
  have hBridge1 : q11EdgeS004G009082P07LogY = N3.frac (-255455420341) (1943567835211) := rfl
  have hInt2 : (1943567835211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1943567835211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3777455930066772851414521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-255455420341 : Int) * (-255455420341 : Int) * (3777455930066772851414521 : Int) = (65257471781596996556281 : Int) * 1943567835211 * 1943567835211 := rfl
  have hBridge6 : (q11EdgeS004G009082P07LogY * q11EdgeS004G009082P07LogY) = N3.frac (65257471781596996556281) (3777455930066772851414521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G009082P07LogY ^ 2) = (q11EdgeS004G009082P07LogY * q11EdgeS004G009082P07LogY) := pow_two q11EdgeS004G009082P07LogY
  have hBridge8 : (q11EdgeS004G009082P07LogY ^ 2) = N3.frac (65257471781596996556281) (3777455930066772851414521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G009082P07LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G009082P07LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G009082P07LogH5_exact : hsum (q11EdgeS004G009082P07LogY ^ 2) 5 1 = q11EdgeS004G009082P07LogH5 := by
  have hBridge1 : q11EdgeS004G009082P07LogY = N3.frac (-255455420341) (1943567835211) := rfl
  have hInt2 : (1943567835211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1943567835211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3777455930066772851414521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-255455420341 : Int) * (-255455420341 : Int) * (3777455930066772851414521 : Int) = (65257471781596996556281 : Int) * 1943567835211 * 1943567835211 := rfl
  have hBridge6 : (q11EdgeS004G009082P07LogY * q11EdgeS004G009082P07LogY) = N3.frac (65257471781596996556281) (3777455930066772851414521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G009082P07LogY ^ 2) = (q11EdgeS004G009082P07LogY * q11EdgeS004G009082P07LogY) := pow_two q11EdgeS004G009082P07LogY
  have hBridge8 : (q11EdgeS004G009082P07LogY ^ 2) = N3.frac (65257471781596996556281) (3777455930066772851414521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G009082P07LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G009082P07LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3777455930066772851414521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (65257471781596996556281 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3777455930066772851414521 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G009082P07LogY ^ 2) * q11EdgeS004G009082P07LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G009082P07LogY ^ 2) * q11EdgeS004G009082P07LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G009082P07LogY ^ 2) * q11EdgeS004G009082P07LogH6)) = q11EdgeS004G009082P07LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G009082P07LogY ^ 2) 5 0 q11EdgeS004G009082P07LogH6 q11EdgeS004G009082P07LogH5 q11EdgeS004G009082P07LogH6_exact hBridge32
theorem q11EdgeS004G009082P07LogH4_exact : hsum (q11EdgeS004G009082P07LogY ^ 2) 4 2 = q11EdgeS004G009082P07LogH4 := by
  have hBridge1 : q11EdgeS004G009082P07LogY = N3.frac (-255455420341) (1943567835211) := rfl
  have hInt2 : (1943567835211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1943567835211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3777455930066772851414521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-255455420341 : Int) * (-255455420341 : Int) * (3777455930066772851414521 : Int) = (65257471781596996556281 : Int) * 1943567835211 * 1943567835211 := rfl
  have hBridge6 : (q11EdgeS004G009082P07LogY * q11EdgeS004G009082P07LogY) = N3.frac (65257471781596996556281) (3777455930066772851414521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G009082P07LogY ^ 2) = (q11EdgeS004G009082P07LogY * q11EdgeS004G009082P07LogY) := pow_two q11EdgeS004G009082P07LogY
  have hBridge8 : (q11EdgeS004G009082P07LogY ^ 2) = N3.frac (65257471781596996556281) (3777455930066772851414521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G009082P07LogH4 = N3.frac (3830848406978988575869660) (33997103370600955662730689) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G009082P07LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3777455930066772851414521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3777455930066772851414521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (65257471781596996556281 : Int) * (1 : Int) * (3777455930066772851414521 : Int) = (5932497434690636050571 : Int) * 3777455930066772851414521 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G009082P07LogY ^ 2) * q11EdgeS004G009082P07LogH5) = N3.frac (5932497434690636050571) (3777455930066772851414521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3777455930066772851414521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (33997103370600955662730689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3777455930066772851414521 + (5932497434690636050571 : Int) * 9) * (33997103370600955662730689 : Int) = (3830848406978988575869660 : Int) * 9 * 3777455930066772851414521 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G009082P07LogY ^ 2) * q11EdgeS004G009082P07LogH5)) = N3.frac (3830848406978988575869660) (33997103370600955662730689) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (33997103370600955662730689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (33997103370600955662730689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3830848406978988575869660 : Int) * 33997103370600955662730689 = (3830848406978988575869660 : Int) * 33997103370600955662730689 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G009082P07LogY ^ 2) * q11EdgeS004G009082P07LogH5)) = q11EdgeS004G009082P07LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G009082P07LogY ^ 2) 4 1 q11EdgeS004G009082P07LogH5 q11EdgeS004G009082P07LogH4 q11EdgeS004G009082P07LogH5_exact hBridge32
theorem q11EdgeS004G009082P07LogH3_exact : hsum (q11EdgeS004G009082P07LogY ^ 2) 3 3 = q11EdgeS004G009082P07LogH3 := by
  have hBridge1 : q11EdgeS004G009082P07LogY = N3.frac (-255455420341) (1943567835211) := rfl
  have hInt2 : (1943567835211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1943567835211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3777455930066772851414521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-255455420341 : Int) * (-255455420341 : Int) * (3777455930066772851414521 : Int) = (65257471781596996556281 : Int) * 1943567835211 * 1943567835211 := rfl
  have hBridge6 : (q11EdgeS004G009082P07LogY * q11EdgeS004G009082P07LogY) = N3.frac (65257471781596996556281) (3777455930066772851414521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G009082P07LogY ^ 2) = (q11EdgeS004G009082P07LogY * q11EdgeS004G009082P07LogY) := pow_two q11EdgeS004G009082P07LogY
  have hBridge8 : (q11EdgeS004G009082P07LogY ^ 2) = N3.frac (65257471781596996556281) (3777455930066772851414521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G009082P07LogH3 = N3.frac (130172500105095701240032726916759852904598099276189) (898957918126587558146168588846720399043965888544783) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G009082P07LogH4 = N3.frac (3830848406978988575869660) (33997103370600955662730689) := rfl
  have hInt19 : (3777455930066772851414521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (33997103370600955662730689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (128422559732369651163738369835245771291995126934969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (65257471781596996556281 : Int) * (3830848406978988575869660 : Int) * (128422559732369651163738369835245771291995126934969 : Int) = (249991481818007153756336725930583087514710334460 : Int) * 3777455930066772851414521 * 33997103370600955662730689 := rfl
  have hBridge23 : ((q11EdgeS004G009082P07LogY ^ 2) * q11EdgeS004G009082P07LogH4) = N3.frac (249991481818007153756336725930583087514710334460) (128422559732369651163738369835245771291995126934969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (128422559732369651163738369835245771291995126934969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (898957918126587558146168588846720399043965888544783 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 128422559732369651163738369835245771291995126934969 + (249991481818007153756336725930583087514710334460 : Int) * 7) * (898957918126587558146168588846720399043965888544783 : Int) = (130172500105095701240032726916759852904598099276189 : Int) * 7 * 128422559732369651163738369835245771291995126934969 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G009082P07LogY ^ 2) * q11EdgeS004G009082P07LogH4)) = N3.frac (130172500105095701240032726916759852904598099276189) (898957918126587558146168588846720399043965888544783) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (898957918126587558146168588846720399043965888544783 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (898957918126587558146168588846720399043965888544783 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (130172500105095701240032726916759852904598099276189 : Int) * 898957918126587558146168588846720399043965888544783 = (130172500105095701240032726916759852904598099276189 : Int) * 898957918126587558146168588846720399043965888544783 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G009082P07LogY ^ 2) * q11EdgeS004G009082P07LogH4)) = q11EdgeS004G009082P07LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G009082P07LogY ^ 2) 3 2 q11EdgeS004G009082P07LogH4 q11EdgeS004G009082P07LogH3 q11EdgeS004G009082P07LogH4_exact hBridge32
theorem q11EdgeS004G009082P07LogH2_exact : hsum (q11EdgeS004G009082P07LogY ^ 2) 2 4 = q11EdgeS004G009082P07LogH2 := by
  have hBridge1 : q11EdgeS004G009082P07LogY = N3.frac (-255455420341) (1943567835211) := rfl
  have hInt2 : (1943567835211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1943567835211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3777455930066772851414521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-255455420341 : Int) * (-255455420341 : Int) * (3777455930066772851414521 : Int) = (65257471781596996556281 : Int) * 1943567835211 * 1943567835211 := rfl
  have hBridge6 : (q11EdgeS004G009082P07LogY * q11EdgeS004G009082P07LogY) = N3.frac (65257471781596996556281) (3777455930066772851414521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G009082P07LogY ^ 2) = (q11EdgeS004G009082P07LogY * q11EdgeS004G009082P07LogY) := pow_two q11EdgeS004G009082P07LogY
  have hBridge8 : (q11EdgeS004G009082P07LogY ^ 2) = N3.frac (65257471781596996556281) (3777455930066772851414521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G009082P07LogH2 = N3.frac (3438247559969499719639743471199610842995948372441508584036281346130313459488) (16978869593538793228392190540285374925074227745312821385850885930859024969715) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G009082P07LogH3 = N3.frac (130172500105095701240032726916759852904598099276189) (898957918126587558146168588846720399043965888544783) := rfl
  have hInt19 : (3777455930066772851414521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (898957918126587558146168588846720399043965888544783 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3395773918707758645678438108057074985014845549062564277170177186171804993943 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (65257471781596996556281 : Int) * (130172500105095701240032726916759852904598099276189 : Int) * (3395773918707758645678438108057074985014845549062564277170177186171804993943 : Int) = (8494728252348214792261072628507171596220564675788861373220831991701693109 : Int) * 3777455930066772851414521 * 898957918126587558146168588846720399043965888544783 := rfl
  have hBridge23 : ((q11EdgeS004G009082P07LogY ^ 2) * q11EdgeS004G009082P07LogH3) = N3.frac (8494728252348214792261072628507171596220564675788861373220831991701693109) (3395773918707758645678438108057074985014845549062564277170177186171804993943) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3395773918707758645678438108057074985014845549062564277170177186171804993943 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (16978869593538793228392190540285374925074227745312821385850885930859024969715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3395773918707758645678438108057074985014845549062564277170177186171804993943 + (8494728252348214792261072628507171596220564675788861373220831991701693109 : Int) * 5) * (16978869593538793228392190540285374925074227745312821385850885930859024969715 : Int) = (3438247559969499719639743471199610842995948372441508584036281346130313459488 : Int) * 5 * 3395773918707758645678438108057074985014845549062564277170177186171804993943 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G009082P07LogY ^ 2) * q11EdgeS004G009082P07LogH3)) = N3.frac (3438247559969499719639743471199610842995948372441508584036281346130313459488) (16978869593538793228392190540285374925074227745312821385850885930859024969715) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (16978869593538793228392190540285374925074227745312821385850885930859024969715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (16978869593538793228392190540285374925074227745312821385850885930859024969715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3438247559969499719639743471199610842995948372441508584036281346130313459488 : Int) * 16978869593538793228392190540285374925074227745312821385850885930859024969715 = (3438247559969499719639743471199610842995948372441508584036281346130313459488 : Int) * 16978869593538793228392190540285374925074227745312821385850885930859024969715 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G009082P07LogY ^ 2) * q11EdgeS004G009082P07LogH3)) = q11EdgeS004G009082P07LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G009082P07LogY ^ 2) 2 3 q11EdgeS004G009082P07LogH3 q11EdgeS004G009082P07LogH2 q11EdgeS004G009082P07LogH3_exact hBridge32
theorem q11EdgeS004G009082P07LogH1_exact : hsum (q11EdgeS004G009082P07LogY ^ 2) 1 5 = q11EdgeS004G009082P07LogH1 := by
  have hBridge1 : q11EdgeS004G009082P07LogY = N3.frac (-255455420341) (1943567835211) := rfl
  have hInt2 : (1943567835211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1943567835211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3777455930066772851414521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-255455420341 : Int) * (-255455420341 : Int) * (3777455930066772851414521 : Int) = (65257471781596996556281 : Int) * 1943567835211 * 1943567835211 := rfl
  have hBridge6 : (q11EdgeS004G009082P07LogY * q11EdgeS004G009082P07LogY) = N3.frac (65257471781596996556281) (3777455930066772851414521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G009082P07LogY ^ 2) = (q11EdgeS004G009082P07LogY * q11EdgeS004G009082P07LogY) := pow_two q11EdgeS004G009082P07LogY
  have hBridge8 : (q11EdgeS004G009082P07LogY ^ 2) = N3.frac (65257471781596996556281) (3777455930066772851414521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G009082P07LogH1 = N3.frac (21603348553770698255857960956031049652416368589523549993545593506213660655929869757230129765250854633) (64136931631943531702189818927833428219331391339003198321507780085278844614031538223203673096936231515) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G009082P07LogH2 = N3.frac (3438247559969499719639743471199610842995948372441508584036281346130313459488) (16978869593538793228392190540285374925074227745312821385850885930859024969715) := rfl
  have hInt19 : (3777455930066772851414521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16978869593538793228392190540285374925074227745312821385850885930859024969715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (64136931631943531702189818927833428219331391339003198321507780085278844614031538223203673096936231515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (65257471781596996556281 : Int) * (3438247559969499719639743471199610842995948372441508584036281346130313459488 : Int) * (64136931631943531702189818927833428219331391339003198321507780085278844614031538223203673096936231515 : Int) = (224371343122854355128021313419906912639238143189150553043000144454045784586023682828905399605444128 : Int) * 3777455930066772851414521 * 16978869593538793228392190540285374925074227745312821385850885930859024969715 := rfl
  have hBridge23 : ((q11EdgeS004G009082P07LogY ^ 2) * q11EdgeS004G009082P07LogH2) = N3.frac (224371343122854355128021313419906912639238143189150553043000144454045784586023682828905399605444128) (64136931631943531702189818927833428219331391339003198321507780085278844614031538223203673096936231515) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (64136931631943531702189818927833428219331391339003198321507780085278844614031538223203673096936231515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (64136931631943531702189818927833428219331391339003198321507780085278844614031538223203673096936231515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 64136931631943531702189818927833428219331391339003198321507780085278844614031538223203673096936231515 + (224371343122854355128021313419906912639238143189150553043000144454045784586023682828905399605444128 : Int) * 3) * (64136931631943531702189818927833428219331391339003198321507780085278844614031538223203673096936231515 : Int) = (21603348553770698255857960956031049652416368589523549993545593506213660655929869757230129765250854633 : Int) * 3 * 64136931631943531702189818927833428219331391339003198321507780085278844614031538223203673096936231515 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G009082P07LogY ^ 2) * q11EdgeS004G009082P07LogH2)) = N3.frac (21603348553770698255857960956031049652416368589523549993545593506213660655929869757230129765250854633) (64136931631943531702189818927833428219331391339003198321507780085278844614031538223203673096936231515) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (64136931631943531702189818927833428219331391339003198321507780085278844614031538223203673096936231515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (64136931631943531702189818927833428219331391339003198321507780085278844614031538223203673096936231515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (21603348553770698255857960956031049652416368589523549993545593506213660655929869757230129765250854633 : Int) * 64136931631943531702189818927833428219331391339003198321507780085278844614031538223203673096936231515 = (21603348553770698255857960956031049652416368589523549993545593506213660655929869757230129765250854633 : Int) * 64136931631943531702189818927833428219331391339003198321507780085278844614031538223203673096936231515 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G009082P07LogY ^ 2) * q11EdgeS004G009082P07LogH2)) = q11EdgeS004G009082P07LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G009082P07LogY ^ 2) 1 4 q11EdgeS004G009082P07LogH2 q11EdgeS004G009082P07LogH1 q11EdgeS004G009082P07LogH2_exact hBridge32
theorem q11EdgeS004G009082P07LogH0_exact : hsum (q11EdgeS004G009082P07LogY ^ 2) 0 6 = q11EdgeS004G009082P07LogH0 := by
  have hBridge1 : q11EdgeS004G009082P07LogY = N3.frac (-255455420341) (1943567835211) := rfl
  have hInt2 : (1943567835211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1943567835211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3777455930066772851414521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-255455420341 : Int) * (-255455420341 : Int) * (3777455930066772851414521 : Int) = (65257471781596996556281 : Int) * 1943567835211 * 1943567835211 := rfl
  have hBridge6 : (q11EdgeS004G009082P07LogY * q11EdgeS004G009082P07LogY) = N3.frac (65257471781596996556281) (3777455930066772851414521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G009082P07LogY ^ 2) = (q11EdgeS004G009082P07LogY * q11EdgeS004G009082P07LogY) := pow_two q11EdgeS004G009082P07LogY
  have hBridge8 : (q11EdgeS004G009082P07LogY ^ 2) = N3.frac (65257471781596996556281) (3777455930066772851414521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G009082P07LogH0 = N3.frac (243684212638007972686890038847988055317229532158554852730970074580522242624738238619641570282880720467934875395796696022929188) (242274432729372277059622982814339587337051332035761322600953029143552911157226813361857130897134983430364675269267702888829315) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G009082P07LogH1 = N3.frac (21603348553770698255857960956031049652416368589523549993545593506213660655929869757230129765250854633) (64136931631943531702189818927833428219331391339003198321507780085278844614031538223203673096936231515) := rfl
  have hInt19 : (3777455930066772851414521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (64136931631943531702189818927833428219331391339003198321507780085278844614031538223203673096936231515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (242274432729372277059622982814339587337051332035761322600953029143552911157226813361857130897134983430364675269267702888829315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (65257471781596996556281 : Int) * (21603348553770698255857960956031049652416368589523549993545593506213660655929869757230129765250854633 : Int) * (242274432729372277059622982814339587337051332035761322600953029143552911157226813361857130897134983430364675269267702888829315 : Int) = (1409779908635695627267056033648467980178200122793530130017045436969331467511425257784439385745737037570200126528993134099873 : Int) * 3777455930066772851414521 * 64136931631943531702189818927833428219331391339003198321507780085278844614031538223203673096936231515 := rfl
  have hBridge23 : ((q11EdgeS004G009082P07LogY ^ 2) * q11EdgeS004G009082P07LogH1) = N3.frac (1409779908635695627267056033648467980178200122793530130017045436969331467511425257784439385745737037570200126528993134099873) (242274432729372277059622982814339587337051332035761322600953029143552911157226813361857130897134983430364675269267702888829315) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (242274432729372277059622982814339587337051332035761322600953029143552911157226813361857130897134983430364675269267702888829315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (242274432729372277059622982814339587337051332035761322600953029143552911157226813361857130897134983430364675269267702888829315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 242274432729372277059622982814339587337051332035761322600953029143552911157226813361857130897134983430364675269267702888829315 + (1409779908635695627267056033648467980178200122793530130017045436969331467511425257784439385745737037570200126528993134099873 : Int) * 1) * (242274432729372277059622982814339587337051332035761322600953029143552911157226813361857130897134983430364675269267702888829315 : Int) = (243684212638007972686890038847988055317229532158554852730970074580522242624738238619641570282880720467934875395796696022929188 : Int) * 1 * 242274432729372277059622982814339587337051332035761322600953029143552911157226813361857130897134983430364675269267702888829315 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G009082P07LogY ^ 2) * q11EdgeS004G009082P07LogH1)) = N3.frac (243684212638007972686890038847988055317229532158554852730970074580522242624738238619641570282880720467934875395796696022929188) (242274432729372277059622982814339587337051332035761322600953029143552911157226813361857130897134983430364675269267702888829315) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (242274432729372277059622982814339587337051332035761322600953029143552911157226813361857130897134983430364675269267702888829315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (242274432729372277059622982814339587337051332035761322600953029143552911157226813361857130897134983430364675269267702888829315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (243684212638007972686890038847988055317229532158554852730970074580522242624738238619641570282880720467934875395796696022929188 : Int) * 242274432729372277059622982814339587337051332035761322600953029143552911157226813361857130897134983430364675269267702888829315 = (243684212638007972686890038847988055317229532158554852730970074580522242624738238619641570282880720467934875395796696022929188 : Int) * 242274432729372277059622982814339587337051332035761322600953029143552911157226813361857130897134983430364675269267702888829315 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G009082P07LogY ^ 2) * q11EdgeS004G009082P07LogH1)) = q11EdgeS004G009082P07LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G009082P07LogY ^ 2) 0 5 q11EdgeS004G009082P07LogH1 q11EdgeS004G009082P07LogH0 q11EdgeS004G009082P07LogH1_exact hBridge32
theorem q11EdgeS004G009082P07LogP0_exact : (q11EdgeS004G009082P07LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G009082P07LogP0 := by
  have hBridge1 : q11EdgeS004G009082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G009082P07LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G009082P07LogP1_exact : (q11EdgeS004G009082P07LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G009082P07LogP1 := by
  have hBridge1 : q11EdgeS004G009082P07LogP1 = N3.frac (65257471781596996556281) (3777455930066772851414521) := rfl
  have hBridge2 : q11EdgeS004G009082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G009082P07LogY = N3.frac (-255455420341) (1943567835211) := rfl
  have hInt4 : (1943567835211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1943567835211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3777455930066772851414521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-255455420341 : Int) * (-255455420341 : Int) * (3777455930066772851414521 : Int) = (65257471781596996556281 : Int) * 1943567835211 * 1943567835211 := rfl
  have hBridge8 : (q11EdgeS004G009082P07LogY * q11EdgeS004G009082P07LogY) = N3.frac (65257471781596996556281) (3777455930066772851414521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G009082P07LogY ^ 2) = (q11EdgeS004G009082P07LogY * q11EdgeS004G009082P07LogY) := pow_two q11EdgeS004G009082P07LogY
  have hBridge10 : (q11EdgeS004G009082P07LogY ^ 2) = N3.frac (65257471781596996556281) (3777455930066772851414521) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3777455930066772851414521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3777455930066772851414521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (65257471781596996556281 : Int) * (3777455930066772851414521 : Int) = (65257471781596996556281 : Int) * 1 * 3777455930066772851414521 := rfl
  have hBridge15 : (q11EdgeS004G009082P07LogP0 * (q11EdgeS004G009082P07LogY ^ 2)) = N3.frac (65257471781596996556281) (3777455930066772851414521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3777455930066772851414521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3777455930066772851414521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (65257471781596996556281 : Int) * 3777455930066772851414521 = (65257471781596996556281 : Int) * 3777455930066772851414521 := rfl
  have hBridge19 : (q11EdgeS004G009082P07LogP0 * (q11EdgeS004G009082P07LogY ^ 2)) = q11EdgeS004G009082P07LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G009082P07LogY ^ 2) 0 q11EdgeS004G009082P07LogP0 q11EdgeS004G009082P07LogP1 q11EdgeS004G009082P07LogP0_exact hBridge19
theorem q11EdgeS004G009082P07LogP2_exact : (q11EdgeS004G009082P07LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G009082P07LogP2 := by
  have hBridge1 : q11EdgeS004G009082P07LogP2 = N3.frac (4258537623325928283811079476501133373200550961) (14269173303596627907082041092805085699110569659441) := rfl
  have hBridge2 : q11EdgeS004G009082P07LogP1 = N3.frac (65257471781596996556281) (3777455930066772851414521) := rfl
  have hBridge3 : q11EdgeS004G009082P07LogY = N3.frac (-255455420341) (1943567835211) := rfl
  have hInt4 : (1943567835211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1943567835211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3777455930066772851414521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-255455420341 : Int) * (-255455420341 : Int) * (3777455930066772851414521 : Int) = (65257471781596996556281 : Int) * 1943567835211 * 1943567835211 := rfl
  have hBridge8 : (q11EdgeS004G009082P07LogY * q11EdgeS004G009082P07LogY) = N3.frac (65257471781596996556281) (3777455930066772851414521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G009082P07LogY ^ 2) = (q11EdgeS004G009082P07LogY * q11EdgeS004G009082P07LogY) := pow_two q11EdgeS004G009082P07LogY
  have hBridge10 : (q11EdgeS004G009082P07LogY ^ 2) = N3.frac (65257471781596996556281) (3777455930066772851414521) := hBridge9.trans hBridge8
  have hInt11 : (3777455930066772851414521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3777455930066772851414521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (14269173303596627907082041092805085699110569659441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (65257471781596996556281 : Int) * (65257471781596996556281 : Int) * (14269173303596627907082041092805085699110569659441 : Int) = (4258537623325928283811079476501133373200550961 : Int) * 3777455930066772851414521 * 3777455930066772851414521 := rfl
  have hBridge15 : (q11EdgeS004G009082P07LogP1 * (q11EdgeS004G009082P07LogY ^ 2)) = N3.frac (4258537623325928283811079476501133373200550961) (14269173303596627907082041092805085699110569659441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (14269173303596627907082041092805085699110569659441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (14269173303596627907082041092805085699110569659441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4258537623325928283811079476501133373200550961 : Int) * 14269173303596627907082041092805085699110569659441 = (4258537623325928283811079476501133373200550961 : Int) * 14269173303596627907082041092805085699110569659441 := rfl
  have hBridge19 : (q11EdgeS004G009082P07LogP1 * (q11EdgeS004G009082P07LogY ^ 2)) = q11EdgeS004G009082P07LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G009082P07LogY ^ 2) 1 q11EdgeS004G009082P07LogP1 q11EdgeS004G009082P07LogP2 q11EdgeS004G009082P07LogP1_exact hBridge19
theorem q11EdgeS004G009082P07LogP3_exact : (q11EdgeS004G009082P07LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G009082P07LogP3 := by
  have hBridge1 : q11EdgeS004G009082P07LogP3 = N3.frac (277901398785060904642349931596013754566016668877904141639888845136041) (53901173312821565804419652508842460079600723000993083764605987082092142761) := rfl
  have hBridge2 : q11EdgeS004G009082P07LogP2 = N3.frac (4258537623325928283811079476501133373200550961) (14269173303596627907082041092805085699110569659441) := rfl
  have hBridge3 : q11EdgeS004G009082P07LogY = N3.frac (-255455420341) (1943567835211) := rfl
  have hInt4 : (1943567835211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1943567835211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3777455930066772851414521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-255455420341 : Int) * (-255455420341 : Int) * (3777455930066772851414521 : Int) = (65257471781596996556281 : Int) * 1943567835211 * 1943567835211 := rfl
  have hBridge8 : (q11EdgeS004G009082P07LogY * q11EdgeS004G009082P07LogY) = N3.frac (65257471781596996556281) (3777455930066772851414521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G009082P07LogY ^ 2) = (q11EdgeS004G009082P07LogY * q11EdgeS004G009082P07LogY) := pow_two q11EdgeS004G009082P07LogY
  have hBridge10 : (q11EdgeS004G009082P07LogY ^ 2) = N3.frac (65257471781596996556281) (3777455930066772851414521) := hBridge9.trans hBridge8
  have hInt11 : (14269173303596627907082041092805085699110569659441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3777455930066772851414521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (53901173312821565804419652508842460079600723000993083764605987082092142761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4258537623325928283811079476501133373200550961 : Int) * (65257471781596996556281 : Int) * (53901173312821565804419652508842460079600723000993083764605987082092142761 : Int) = (277901398785060904642349931596013754566016668877904141639888845136041 : Int) * 14269173303596627907082041092805085699110569659441 * 3777455930066772851414521 := rfl
  have hBridge15 : (q11EdgeS004G009082P07LogP2 * (q11EdgeS004G009082P07LogY ^ 2)) = N3.frac (277901398785060904642349931596013754566016668877904141639888845136041) (53901173312821565804419652508842460079600723000993083764605987082092142761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (53901173312821565804419652508842460079600723000993083764605987082092142761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (53901173312821565804419652508842460079600723000993083764605987082092142761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (277901398785060904642349931596013754566016668877904141639888845136041 : Int) * 53901173312821565804419652508842460079600723000993083764605987082092142761 = (277901398785060904642349931596013754566016668877904141639888845136041 : Int) * 53901173312821565804419652508842460079600723000993083764605987082092142761 := rfl
  have hBridge19 : (q11EdgeS004G009082P07LogP2 * (q11EdgeS004G009082P07LogY ^ 2)) = q11EdgeS004G009082P07LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G009082P07LogY ^ 2) 2 q11EdgeS004G009082P07LogP2 q11EdgeS004G009082P07LogP3 q11EdgeS004G009082P07LogP2_exact hBridge19
theorem q11EdgeS004G009082P07LogP4_exact : (q11EdgeS004G009082P07LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G009082P07LogP4 := by
  have hBridge1 : q11EdgeS004G009082P07LogP4 = N3.frac (18135142689282445847124836796034477315793848796458471548479825216453715560128863593958023521) (203609306768074703816475615643915645140734575679375232766691365350091570203274724518106898720432481) := rfl
  have hBridge2 : q11EdgeS004G009082P07LogP3 = N3.frac (277901398785060904642349931596013754566016668877904141639888845136041) (53901173312821565804419652508842460079600723000993083764605987082092142761) := rfl
  have hBridge3 : q11EdgeS004G009082P07LogY = N3.frac (-255455420341) (1943567835211) := rfl
  have hInt4 : (1943567835211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1943567835211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3777455930066772851414521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-255455420341 : Int) * (-255455420341 : Int) * (3777455930066772851414521 : Int) = (65257471781596996556281 : Int) * 1943567835211 * 1943567835211 := rfl
  have hBridge8 : (q11EdgeS004G009082P07LogY * q11EdgeS004G009082P07LogY) = N3.frac (65257471781596996556281) (3777455930066772851414521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G009082P07LogY ^ 2) = (q11EdgeS004G009082P07LogY * q11EdgeS004G009082P07LogY) := pow_two q11EdgeS004G009082P07LogY
  have hBridge10 : (q11EdgeS004G009082P07LogY ^ 2) = N3.frac (65257471781596996556281) (3777455930066772851414521) := hBridge9.trans hBridge8
  have hInt11 : (53901173312821565804419652508842460079600723000993083764605987082092142761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3777455930066772851414521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (203609306768074703816475615643915645140734575679375232766691365350091570203274724518106898720432481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (277901398785060904642349931596013754566016668877904141639888845136041 : Int) * (65257471781596996556281 : Int) * (203609306768074703816475615643915645140734575679375232766691365350091570203274724518106898720432481 : Int) = (18135142689282445847124836796034477315793848796458471548479825216453715560128863593958023521 : Int) * 53901173312821565804419652508842460079600723000993083764605987082092142761 * 3777455930066772851414521 := rfl
  have hBridge15 : (q11EdgeS004G009082P07LogP3 * (q11EdgeS004G009082P07LogY ^ 2)) = N3.frac (18135142689282445847124836796034477315793848796458471548479825216453715560128863593958023521) (203609306768074703816475615643915645140734575679375232766691365350091570203274724518106898720432481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (203609306768074703816475615643915645140734575679375232766691365350091570203274724518106898720432481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (203609306768074703816475615643915645140734575679375232766691365350091570203274724518106898720432481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (18135142689282445847124836796034477315793848796458471548479825216453715560128863593958023521 : Int) * 203609306768074703816475615643915645140734575679375232766691365350091570203274724518106898720432481 = (18135142689282445847124836796034477315793848796458471548479825216453715560128863593958023521 : Int) * 203609306768074703816475615643915645140734575679375232766691365350091570203274724518106898720432481 := rfl
  have hBridge19 : (q11EdgeS004G009082P07LogP3 * (q11EdgeS004G009082P07LogY ^ 2)) = q11EdgeS004G009082P07LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G009082P07LogY ^ 2) 3 q11EdgeS004G009082P07LogP3 q11EdgeS004G009082P07LogP4 q11EdgeS004G009082P07LogP3_exact hBridge19
theorem q11EdgeS004G009082P07LogP5_exact : (q11EdgeS004G009082P07LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G009082P07LogP5 := by
  have hBridge1 : q11EdgeS004G009082P07LogP5 = N3.frac (1183453562301084278740575850579128753490838450002744260076522091533811833252537578314937998574374694021506198285401) (769125183267848498601977723220125674085877244557972452701438187757310829070561312259863907609952328350364048473865723456601) := rfl
  have hBridge2 : q11EdgeS004G009082P07LogP4 = N3.frac (18135142689282445847124836796034477315793848796458471548479825216453715560128863593958023521) (203609306768074703816475615643915645140734575679375232766691365350091570203274724518106898720432481) := rfl
  have hBridge3 : q11EdgeS004G009082P07LogY = N3.frac (-255455420341) (1943567835211) := rfl
  have hInt4 : (1943567835211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1943567835211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3777455930066772851414521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-255455420341 : Int) * (-255455420341 : Int) * (3777455930066772851414521 : Int) = (65257471781596996556281 : Int) * 1943567835211 * 1943567835211 := rfl
  have hBridge8 : (q11EdgeS004G009082P07LogY * q11EdgeS004G009082P07LogY) = N3.frac (65257471781596996556281) (3777455930066772851414521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G009082P07LogY ^ 2) = (q11EdgeS004G009082P07LogY * q11EdgeS004G009082P07LogY) := pow_two q11EdgeS004G009082P07LogY
  have hBridge10 : (q11EdgeS004G009082P07LogY ^ 2) = N3.frac (65257471781596996556281) (3777455930066772851414521) := hBridge9.trans hBridge8
  have hInt11 : (203609306768074703816475615643915645140734575679375232766691365350091570203274724518106898720432481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3777455930066772851414521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (769125183267848498601977723220125674085877244557972452701438187757310829070561312259863907609952328350364048473865723456601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (18135142689282445847124836796034477315793848796458471548479825216453715560128863593958023521 : Int) * (65257471781596996556281 : Int) * (769125183267848498601977723220125674085877244557972452701438187757310829070561312259863907609952328350364048473865723456601 : Int) = (1183453562301084278740575850579128753490838450002744260076522091533811833252537578314937998574374694021506198285401 : Int) * 203609306768074703816475615643915645140734575679375232766691365350091570203274724518106898720432481 * 3777455930066772851414521 := rfl
  have hBridge15 : (q11EdgeS004G009082P07LogP4 * (q11EdgeS004G009082P07LogY ^ 2)) = N3.frac (1183453562301084278740575850579128753490838450002744260076522091533811833252537578314937998574374694021506198285401) (769125183267848498601977723220125674085877244557972452701438187757310829070561312259863907609952328350364048473865723456601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (769125183267848498601977723220125674085877244557972452701438187757310829070561312259863907609952328350364048473865723456601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (769125183267848498601977723220125674085877244557972452701438187757310829070561312259863907609952328350364048473865723456601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1183453562301084278740575850579128753490838450002744260076522091533811833252537578314937998574374694021506198285401 : Int) * 769125183267848498601977723220125674085877244557972452701438187757310829070561312259863907609952328350364048473865723456601 = (1183453562301084278740575850579128753490838450002744260076522091533811833252537578314937998574374694021506198285401 : Int) * 769125183267848498601977723220125674085877244557972452701438187757310829070561312259863907609952328350364048473865723456601 := rfl
  have hBridge19 : (q11EdgeS004G009082P07LogP4 * (q11EdgeS004G009082P07LogY ^ 2)) = q11EdgeS004G009082P07LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G009082P07LogY ^ 2) 4 q11EdgeS004G009082P07LogP4 q11EdgeS004G009082P07LogP5 q11EdgeS004G009082P07LogP4_exact hBridge19
theorem q11EdgeS004G009082P07LogP6_exact : (q11EdgeS004G009082P07LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G009082P07LogP6 := by
  have hBridge1 : q11EdgeS004G009082P07LogP6 = N3.frac (77229187446693450446828095989338039621072707678411201636438307407156047838026453593253956310390436152837882321509938621098261743797153681) (2905336484498827770967147741286857817227831426351513827236604178610060170788890016602167919961237061446777952350838510599501014177740117092404703121) := rfl
  have hBridge2 : q11EdgeS004G009082P07LogP5 = N3.frac (1183453562301084278740575850579128753490838450002744260076522091533811833252537578314937998574374694021506198285401) (769125183267848498601977723220125674085877244557972452701438187757310829070561312259863907609952328350364048473865723456601) := rfl
  have hBridge3 : q11EdgeS004G009082P07LogY = N3.frac (-255455420341) (1943567835211) := rfl
  have hInt4 : (1943567835211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1943567835211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3777455930066772851414521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-255455420341 : Int) * (-255455420341 : Int) * (3777455930066772851414521 : Int) = (65257471781596996556281 : Int) * 1943567835211 * 1943567835211 := rfl
  have hBridge8 : (q11EdgeS004G009082P07LogY * q11EdgeS004G009082P07LogY) = N3.frac (65257471781596996556281) (3777455930066772851414521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G009082P07LogY ^ 2) = (q11EdgeS004G009082P07LogY * q11EdgeS004G009082P07LogY) := pow_two q11EdgeS004G009082P07LogY
  have hBridge10 : (q11EdgeS004G009082P07LogY ^ 2) = N3.frac (65257471781596996556281) (3777455930066772851414521) := hBridge9.trans hBridge8
  have hInt11 : (769125183267848498601977723220125674085877244557972452701438187757310829070561312259863907609952328350364048473865723456601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3777455930066772851414521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2905336484498827770967147741286857817227831426351513827236604178610060170788890016602167919961237061446777952350838510599501014177740117092404703121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1183453562301084278740575850579128753490838450002744260076522091533811833252537578314937998574374694021506198285401 : Int) * (65257471781596996556281 : Int) * (2905336484498827770967147741286857817227831426351513827236604178610060170788890016602167919961237061446777952350838510599501014177740117092404703121 : Int) = (77229187446693450446828095989338039621072707678411201636438307407156047838026453593253956310390436152837882321509938621098261743797153681 : Int) * 769125183267848498601977723220125674085877244557972452701438187757310829070561312259863907609952328350364048473865723456601 * 3777455930066772851414521 := rfl
  have hBridge15 : (q11EdgeS004G009082P07LogP5 * (q11EdgeS004G009082P07LogY ^ 2)) = N3.frac (77229187446693450446828095989338039621072707678411201636438307407156047838026453593253956310390436152837882321509938621098261743797153681) (2905336484498827770967147741286857817227831426351513827236604178610060170788890016602167919961237061446777952350838510599501014177740117092404703121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2905336484498827770967147741286857817227831426351513827236604178610060170788890016602167919961237061446777952350838510599501014177740117092404703121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2905336484498827770967147741286857817227831426351513827236604178610060170788890016602167919961237061446777952350838510599501014177740117092404703121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (77229187446693450446828095989338039621072707678411201636438307407156047838026453593253956310390436152837882321509938621098261743797153681 : Int) * 2905336484498827770967147741286857817227831426351513827236604178610060170788890016602167919961237061446777952350838510599501014177740117092404703121 = (77229187446693450446828095989338039621072707678411201636438307407156047838026453593253956310390436152837882321509938621098261743797153681 : Int) * 2905336484498827770967147741286857817227831426351513827236604178610060170788890016602167919961237061446777952350838510599501014177740117092404703121 := rfl
  have hBridge19 : (q11EdgeS004G009082P07LogP5 * (q11EdgeS004G009082P07LogY ^ 2)) = q11EdgeS004G009082P07LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G009082P07LogY ^ 2) 5 q11EdgeS004G009082P07LogP5 q11EdgeS004G009082P07LogP6 q11EdgeS004G009082P07LogP5_exact hBridge19
def q11EdgeS004G009082P07LogPositive : QI := ⟨((471409985271 : Rat) / 1099511627776), ((471409985289 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G009082P07LogPositive_exact : logPos q11EdgeS004G009082P07LogArgument q11EdgeS004G009082P07LogK = q11EdgeS004G009082P07LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G009082P07LogArgument q11EdgeS004G009082P07LogK q11EdgeS004G009082P07LogDown q11EdgeS004G009082P07LogUp q11EdgeS004G009082P07LogY q11EdgeS004G009082P07LogH0 q11EdgeS004G009082P07LogP6 q11EdgeS004G009082P07LogPositive
    q11EdgeS004G009082P07LogDown_exact q11EdgeS004G009082P07LogUp_exact q11EdgeS004G009082P07LogY_exact q11EdgeS004G009082P07LogH0_exact q11EdgeS004G009082P07LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G009082P07LogDown = N3.frac (844056207435) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G009082P07LogUp = N3.frac (211014051859) (274877906944) := rfl
  have hBridge6 : q11EdgeS004G009082P07LogY = N3.frac (-255455420341) (1943567835211) := rfl
  have hBridge7 : q11EdgeS004G009082P07LogH0 = N3.frac (243684212638007972686890038847988055317229532158554852730970074580522242624738238619641570282880720467934875395796696022929188) (242274432729372277059622982814339587337051332035761322600953029143552911157226813361857130897134983430364675269267702888829315) := rfl
  have hBridge8 : q11EdgeS004G009082P07LogP6 = N3.frac (77229187446693450446828095989338039621072707678411201636438307407156047838026453593253956310390436152837882321509938621098261743797153681) (2905336484498827770967147741286857817227831426351513827236604178610060170788890016602167919961237061446777952350838510599501014177740117092404703121) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (844056207435 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 844056207434 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G009082P07LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1943567835211 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1943567835210 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-255455420341 : Int) * 1 < (0 : Int) * 1943567835211 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 255455420340 rfl
  have hBridge16 : q11EdgeS004G009082P07LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G009082P07LogY) = N3.frac (255455420341) (1943567835211) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-255455420341) (1943567835211))
  have hInt18 : (1943567835211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (242274432729372277059622982814339587337051332035761322600953029143552911157226813361857130897134983430364675269267702888829315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (470876794746799122739689157084288648089291925616728607403816486858028124895088326503828593096408102067810226677375617820880722748626010465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-255455420341 : Int) * (243684212638007972686890038847988055317229532158554852730970074580522242624738238619641570282880720467934875395796696022929188 : Int) * (470876794746799122739689157084288648089291925616728607403816486858028124895088326503828593096408102067810226677375617820880722748626010465 : Int) = (-62250452969907951135638742053958608073210030237142406963495312190659428741002493871676496955370588723501225806446703727116378694617813108 : Int) * 1943567835211 * 242274432729372277059622982814339587337051332035761322600953029143552911157226813361857130897134983430364675269267702888829315 := rfl
  have hBridge22 : (q11EdgeS004G009082P07LogY * q11EdgeS004G009082P07LogH0) = N3.frac (-62250452969907951135638742053958608073210030237142406963495312190659428741002493871676496955370588723501225806446703727116378694617813108) (470876794746799122739689157084288648089291925616728607403816486858028124895088326503828593096408102067810226677375617820880722748626010465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (470876794746799122739689157084288648089291925616728607403816486858028124895088326503828593096408102067810226677375617820880722748626010465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (470876794746799122739689157084288648089291925616728607403816486858028124895088326503828593096408102067810226677375617820880722748626010465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-62250452969907951135638742053958608073210030237142406963495312190659428741002493871676496955370588723501225806446703727116378694617813108 : Int) * (470876794746799122739689157084288648089291925616728607403816486858028124895088326503828593096408102067810226677375617820880722748626010465 : Int) = (-124500905939815902271277484107917216146420060474284813926990624381318857482004987743352993910741177447002451612893407454232757389235626216 : Int) * 1 * 470876794746799122739689157084288648089291925616728607403816486858028124895088326503828593096408102067810226677375617820880722748626010465 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G009082P07LogY * q11EdgeS004G009082P07LogH0)) = N3.frac (-124500905939815902271277484107917216146420060474284813926990624381318857482004987743352993910741177447002451612893407454232757389235626216) (470876794746799122739689157084288648089291925616728607403816486858028124895088326503828593096408102067810226677375617820880722748626010465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1943567835211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2905336484498827770967147741286857817227831426351513827236604178610060170788890016602167919961237061446777952350838510599501014177740117092404703121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5646718541736923749085747851332106535193849026494046109134980233720031437046615907657045354008572230549697212541522512426523663942229378561434668495197105393531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (255455420341 : Int) * (77229187446693450446828095989338039621072707678411201636438307407156047838026453593253956310390436152837882321509938621098261743797153681 : Int) * (5646718541736923749085747851332106535193849026494046109134980233720031437046615907657045354008572230549697212541522512426523663942229378561434668495197105393531 : Int) = (19728614541788955914466125531125045165742040901311551765079254880809622031843351986542219251232038333249524148469614276261766384826141543019230425221 : Int) * 1943567835211 * 2905336484498827770967147741286857817227831426351513827236604178610060170788890016602167919961237061446777952350838510599501014177740117092404703121 := rfl
  have hBridge32 : ((-q11EdgeS004G009082P07LogY) * q11EdgeS004G009082P07LogP6) = N3.frac (19728614541788955914466125531125045165742040901311551765079254880809622031843351986542219251232038333249524148469614276261766384826141543019230425221) (5646718541736923749085747851332106535193849026494046109134980233720031437046615907657045354008572230549697212541522512426523663942229378561434668495197105393531) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1943567835211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1943567835211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3777455930066772851414521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-255455420341 : Int) * (-255455420341 : Int) * (3777455930066772851414521 : Int) = (65257471781596996556281 : Int) * 1943567835211 * 1943567835211 := rfl
  have hBridge37 : (q11EdgeS004G009082P07LogY * q11EdgeS004G009082P07LogY) = N3.frac (65257471781596996556281) (3777455930066772851414521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G009082P07LogY ^ 2) = (q11EdgeS004G009082P07LogY * q11EdgeS004G009082P07LogY) := pow_two q11EdgeS004G009082P07LogY
  have hBridge39 : (q11EdgeS004G009082P07LogY ^ 2) = N3.frac (65257471781596996556281) (3777455930066772851414521) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3777455930066772851414521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3777455930066772851414521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3777455930066772851414521 - (65257471781596996556281 : Int) * 1) * (3777455930066772851414521 : Int) = (3712198458285175854858240 : Int) * 1 * 3777455930066772851414521 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G009082P07LogY ^ 2)) = N3.frac (3712198458285175854858240) (3777455930066772851414521) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (5646718541736923749085747851332106535193849026494046109134980233720031437046615907657045354008572230549697212541522512426523663942229378561434668495197105393531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3777455930066772851414521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5549168607940739353475724692840795713111546412583047040914742556740522284677611766270865289571163049140838957102071329469213848964486117610902172453174918512640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3712198458285175854858240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (19728614541788955914466125531125045165742040901311551765079254880809622031843351986542219251232038333249524148469614276261766384826141543019230425221 : Int) * 3777455930066772851414521 * (5549168607940739353475724692840795713111546412583047040914742556740522284677611766270865289571163049140838957102071329469213848964486117610902172453174918512640 : Int) = (19728614541788955914466125531125045165742040901311551765079254880809622031843351986542219251232038333249524148469614276261766384826141543019230425221 : Int) * 5646718541736923749085747851332106535193849026494046109134980233720031437046615907657045354008572230549697212541522512426523663942229378561434668495197105393531 * (3712198458285175854858240 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G009082P07LogY) * q11EdgeS004G009082P07LogP6) / ((1 : Rat) - (q11EdgeS004G009082P07LogY ^ 2))) = N3.frac (19728614541788955914466125531125045165742040901311551765079254880809622031843351986542219251232038333249524148469614276261766384826141543019230425221) (5549168607940739353475724692840795713111546412583047040914742556740522284677611766270865289571163049140838957102071329469213848964486117610902172453174918512640) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (5549168607940739353475724692840795713111546412583047040914742556740522284677611766270865289571163049140838957102071329469213848964486117610902172453174918512640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2774584303970369676737862346420397856555773206291523520457371278370261142338805883135432644785581524570419478551035664734606924482243058805451086226587459256320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (19728614541788955914466125531125045165742040901311551765079254880809622031843351986542219251232038333249524148469614276261766384826141543019230425221 : Int) * (2774584303970369676737862346420397856555773206291523520457371278370261142338805883135432644785581524570419478551035664734606924482243058805451086226587459256320 : Int) = (19728614541788955914466125531125045165742040901311551765079254880809622031843351986542219251232038333249524148469614276261766384826141543019230425221 : Int) * 1 * 5549168607940739353475724692840795713111546412583047040914742556740522284677611766270865289571163049140838957102071329469213848964486117610902172453174918512640 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G009082P07LogY) * q11EdgeS004G009082P07LogP6) / ((1 : Rat) - (q11EdgeS004G009082P07LogY ^ 2)))) = N3.frac (19728614541788955914466125531125045165742040901311551765079254880809622031843351986542219251232038333249524148469614276261766384826141543019230425221) (2774584303970369676737862346420397856555773206291523520457371278370261142338805883135432644785581524570419478551035664734606924482243058805451086226587459256320) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS004G009082P07LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS004G009082P07LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS004G009082P07LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G009082P07LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((211014051859 : Int) * 1099511627776 - (844056207435 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS004G009082P07LogUp - q11EdgeS004G009082P07LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (844056207435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (844056207435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (844056207435 : Int) = (1 : Int) * 1099511627776 * (844056207435 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G009082P07LogUp - q11EdgeS004G009082P07LogDown) / q11EdgeS004G009082P07LogDown) = N3.frac (1) (844056207435) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (470876794746799122739689157084288648089291925616728607403816486858028124895088326503828593096408102067810226677375617820880722748626010465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (2774584303970369676737862346420397856555773206291523520457371278370261142338805883135432644785581524570419478551035664734606924482243058805451086226587459256320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (1189107558844444147173369577037313367095331374124938651624587690730111918145202521343756847765249224815894062236158142029117253349532739488050465525680339681280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-124500905939815902271277484107917216146420060474284813926990624381318857482004987743352993910741177447002451612893407454232757389235626216 : Int) * 2774584303970369676737862346420397856555773206291523520457371278370261142338805883135432644785581524570419478551035664734606924482243058805451086226587459256320 - (19728614541788955914466125531125045165742040901311551765079254880809622031843351986542219251232038333249524148469614276261766384826141543019230425221 : Int) * 470876794746799122739689157084288648089291925616728607403816486858028124895088326503828593096408102067810226677375617820880722748626010465) * (1189107558844444147173369577037313367095331374124938651624587690730111918145202521343756847765249224815894062236158142029117253349532739488050465525680339681280 : Int) = (-314402769453960076638540371747226633076020365580925933370345011954489687747324490086396839288424877705408673670012715846544451361519687603340711506947134337081 : Int) * 470876794746799122739689157084288648089291925616728607403816486858028124895088326503828593096408102067810226677375617820880722748626010465 * 2774584303970369676737862346420397856555773206291523520457371278370261142338805883135432644785581524570419478551035664734606924482243058805451086226587459256320 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G009082P07LogY * q11EdgeS004G009082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS004G009082P07LogY) * q11EdgeS004G009082P07LogP6) / ((1 : Rat) - (q11EdgeS004G009082P07LogY ^ 2))))) = N3.frac (-314402769453960076638540371747226633076020365580925933370345011954489687747324490086396839288424877705408673670012715846544451361519687603340711506947134337081) (1189107558844444147173369577037313367095331374124938651624587690730111918145202521343756847765249224815894062236158142029117253349532739488050465525680339681280) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G009082P07LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (1189107558844444147173369577037313367095331374124938651624587690730111918145202521343756847765249224815894062236158142029117253349532739488050465525680339681280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (113402133831447996823632199958545052251370561039441933786829728196154777349968196997047123695874140245046049331298650935088849387124322842412039330070528000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-314402769453960076638540371747226633076020365580925933370345011954489687747324490086396839288424877705408673670012715846544451361519687603340711506947134337081 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 1189107558844444147173369577037313367095331374124938651624587690730111918145202521343756847765249224815894062236158142029117253349532739488050465525680339681280) * (113402133831447996823632199958545052251370561039441933786829728196154777349968196997047123695874140245046049331298650935088849387124322842412039330070528000000000000000000000 : Int) = (48620584711226047764723924125132274232775327592075890874555294555461125718148754954983981408472576066593108836877821910218837399567830823960628684508655813916044249789046551 : Int) * 1189107558844444147173369577037313367095331374124938651624587690730111918145202521343756847765249224815894062236158142029117253349532739488050465525680339681280 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G009082P07LogY * q11EdgeS004G009082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS004G009082P07LogY) * q11EdgeS004G009082P07LogP6) / ((1 : Rat) - (q11EdgeS004G009082P07LogY ^ 2))))) + ((q11EdgeS004G009082P07LogK : Rat) * L2.lo)) = N3.frac (48620584711226047764723924125132274232775327592075890874555294555461125718148754954983981408472576066593108836877821910218837399567830823960628684508655813916044249789046551) (113402133831447996823632199958545052251370561039441933786829728196154777349968196997047123695874140245046049331298650935088849387124322842412039330070528000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (470876794746799122739689157084288648089291925616728607403816486858028124895088326503828593096408102067810226677375617820880722748626010465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2774584303970369676737862346420397856555773206291523520457371278370261142338805883135432644785581524570419478551035664734606924482243058805451086226587459256320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (8323752911911109030213587039261193569667319618874570561372113835110783427016417649406297934356744573711258435653106994203820773446729176416353258679762377768960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-124500905939815902271277484107917216146420060474284813926990624381318857482004987743352993910741177447002451612893407454232757389235626216 : Int) * 2774584303970369676737862346420397856555773206291523520457371278370261142338805883135432644785581524570419478551035664734606924482243058805451086226587459256320 + (19728614541788955914466125531125045165742040901311551765079254880809622031843351986542219251232038333249524148469614276261766384826141543019230425221 : Int) * 470876794746799122739689157084288648089291925616728607403816486858028124895088326503828593096408102067810226677375617820880722748626010465) * (8323752911911109030213587039261193569667319618874570561372113835110783427016417649406297934356744573711258435653106994203820773446729176416353258679762377768960 : Int) = (-2200819386059348849219048866743789678345392288072029288184545773090952284946413698413717763099720828430468485690591866034993473873067214914428131290514557808241 : Int) * 470876794746799122739689157084288648089291925616728607403816486858028124895088326503828593096408102067810226677375617820880722748626010465 * 2774584303970369676737862346420397856555773206291523520457371278370261142338805883135432644785581524570419478551035664734606924482243058805451086226587459256320 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G009082P07LogY * q11EdgeS004G009082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS004G009082P07LogY) * q11EdgeS004G009082P07LogP6) / ((1 : Rat) - (q11EdgeS004G009082P07LogY ^ 2))))) = N3.frac (-2200819386059348849219048866743789678345392288072029288184545773090952284946413698413717763099720828430468485690591866034993473873067214914428131290514557808241) (8323752911911109030213587039261193569667319618874570561372113835110783427016417649406297934356744573711258435653106994203820773446729176416353258679762377768960) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (8323752911911109030213587039261193569667319618874570561372113835110783427016417649406297934356744573711258435653106994203820773446729176416353258679762377768960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (844056207435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (1664750582382221806042717407852238713933463923774914112274422767022156685403283529881259586871348914742251687130621398840764154689345835283270651735952475553792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-2200819386059348849219048866743789678345392288072029288184545773090952284946413698413717763099720828430468485690591866034993473873067214914428131290514557808241 : Int) * 844056207435 + (1 : Int) * 8323752911911109030213587039261193569667319618874570561372113835110783427016417649406297934356744573711258435653106994203820773446729176416353258679762377768960) * (1664750582382221806042717407852238713933463923774914112274422767022156685403283529881259586871348914742251687130621398840764154689345835283270651735952475553792 : Int) = (-440163877209897447896861207447008585414503205905850826028032572584580567805206335052583599876700278678506940458486476925604786943977213506804555257593102187645 : Int) * 8323752911911109030213587039261193569667319618874570561372113835110783427016417649406297934356744573711258435653106994203820773446729176416353258679762377768960 * 844056207435 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G009082P07LogY * q11EdgeS004G009082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS004G009082P07LogY) * q11EdgeS004G009082P07LogP6) / ((1 : Rat) - (q11EdgeS004G009082P07LogY ^ 2))))) + ((q11EdgeS004G009082P07LogUp - q11EdgeS004G009082P07LogDown) / q11EdgeS004G009082P07LogDown)) = N3.frac (-440163877209897447896861207447008585414503205905850826028032572584580567805206335052583599876700278678506940458486476925604786943977213506804555257593102187645) (1664750582382221806042717407852238713933463923774914112274422767022156685403283529881259586871348914742251687130621398840764154689345835283270651735952475553792) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G009082P07LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (1664750582382221806042717407852238713933463923774914112274422767022156685403283529881259586871348914742251687130621398840764154689345835283270651735952475553792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (793814936820135977765425399709815365759593927276093536507808097373083441449777378979329865871118981715322345319090556545621945709870259896884275310493696000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-440163877209897447896861207447008585414503205905850826028032572584580567805206335052583599876700278678506940458486476925604786943977213506804555257593102187645 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 1664750582382221806042717407852238713933463923774914112274422767022156685403283529881259586871348914742251687130621398840764154689345835283270651735952475553792) * (793814936820135977765425399709815365759593927276093536507808097373083441449777378979329865871118981715322345319090556545621945709870259896884275310493696000000000000000000000 : Int) = (340344092990811614538175684008396490526514401430100293302474786609888450721641568229139374667971321364117413497321443556267968979134702383817657268354944048791547234283038303 : Int) * 1664750582382221806042717407852238713933463923774914112274422767022156685403283529881259586871348914742251687130621398840764154689345835283270651735952475553792 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G009082P07LogY * q11EdgeS004G009082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS004G009082P07LogY) * q11EdgeS004G009082P07LogP6) / ((1 : Rat) - (q11EdgeS004G009082P07LogY ^ 2))))) + ((q11EdgeS004G009082P07LogUp - q11EdgeS004G009082P07LogDown) / q11EdgeS004G009082P07LogDown)) + ((q11EdgeS004G009082P07LogK : Rat) * L2.hi)) = N3.frac (340344092990811614538175684008396490526514401430100293302474786609888450721641568229139374667971321364117413497321443556267968979134702383817657268354944048791547234283038303) (793814936820135977765425399709815365759593927276093536507808097373083441449777378979329865871118981715322345319090556545621945709870259896884275310493696000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (113402133831447996823632199958545052251370561039441933786829728196154777349968196997047123695874140245046049331298650935088849387124322842412039330070528000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (471409985271 : Int) * 113402133831447996823632199958545052251370561039441933786829728196154777349968196997047123695874140245046049331298650935088849387124322842412039330070528000000000000000000000 ≤ (48620584711226047764723924125132274232775327592075890874555294555461125718148754954983981408472576066593108836877821910218837399567830823960628684508655813916044249789046551 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 78179699251817918895453660583100401688680837898476714059955659266322387165771990470059732448822025915627589525746770916478179991029833538809396849362878088399317905048600576 rfl
  have hInt115 : (48620584711226047764723924125132274232775327592075890874555294555461125718148754954983981408472576066593108836877821910218837399567830823960628684508655813916044249789046551 : Int) * 1099511627776 < ((471409985271 : Int)+1) * 113402133831447996823632199958545052251370561039441933786829728196154777349968196997047123695874140245046049331298650935088849387124322842412039330070528000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 35222434579630077928178539375444650562689723140965219726874068929832390184196206526987391247052114329418459805551880018610669396094489303602642480707649911600682094951399423 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G009082P07LogY * q11EdgeS004G009082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS004G009082P07LogY) * q11EdgeS004G009082P07LogP6) / ((1 : Rat) - (q11EdgeS004G009082P07LogY ^ 2))))) + ((q11EdgeS004G009082P07LogK : Rat) * L2.lo))) = N3.frac (471409985271) 1099511627776 := root129_rdn_cert (471409985271 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (793814936820135977765425399709815365759593927276093536507808097373083441449777378979329865871118981715322345319090556545621945709870259896884275310493696000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((471409985289 : Int)-1) * 793814936820135977765425399709815365759593927276093536507808097373083441449777378979329865871118981715322345319090556545621945709870259896884275310493696000000000000000000000 < (340344092990811614538175684008396490526514401430100293302474786609888450721641568229139374667971321364117413497321443556267968979134702383817657268354944048791547234283038303 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 498639731677530025268656708487100601838479812681377274864162569698918938925307070352674610228694300976638493750927291997995663621707243141447321447453617276134276838486704127 rfl
  have hInt119 : (340344092990811614538175684008396490526514401430100293302474786609888450721641568229139374667971321364117413497321443556267968979134702383817657268354944048791547234283038303 : Int) * 1099511627776 ≤ (471409985289 : Int) * 793814936820135977765425399709815365759593927276093536507808097373083441449777378979329865871118981715322345319090556545621945709870259896884275310493696000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 295175205142605952496768691222714763921114114594716261643645527674164502524470308626655255642424680738683851568163264547626282088163016755436953863040078723865723161513295872 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G009082P07LogY * q11EdgeS004G009082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS004G009082P07LogY) * q11EdgeS004G009082P07LogP6) / ((1 : Rat) - (q11EdgeS004G009082P07LogY ^ 2))))) + ((q11EdgeS004G009082P07LogUp - q11EdgeS004G009082P07LogDown) / q11EdgeS004G009082P07LogDown)) + ((q11EdgeS004G009082P07LogK : Rat) * L2.hi))) = N3.frac (471409985289) 1099511627776 := root129_rup_cert (471409985289 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G009082P07LogPositive.lo = N3.frac (471409985271) (1099511627776) := rfl
  have hBridge122 : q11EdgeS004G009082P07LogPositive.hi = N3.frac (471409985289) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (471409985271 : Int) * 1099511627776 = (471409985271 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G009082P07LogY * q11EdgeS004G009082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS004G009082P07LogY) * q11EdgeS004G009082P07LogP6) / ((1 : Rat) - (q11EdgeS004G009082P07LogY ^ 2))))) + ((q11EdgeS004G009082P07LogK : Rat) * L2.lo))) = q11EdgeS004G009082P07LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (471409985289 : Int) * 1099511627776 = (471409985289 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G009082P07LogY * q11EdgeS004G009082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS004G009082P07LogY) * q11EdgeS004G009082P07LogP6) / ((1 : Rat) - (q11EdgeS004G009082P07LogY ^ 2))))) + ((q11EdgeS004G009082P07LogUp - q11EdgeS004G009082P07LogDown) / q11EdgeS004G009082P07LogDown)) + ((q11EdgeS004G009082P07LogK : Rat) * L2.hi))) = q11EdgeS004G009082P07LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G009082P07LogValue : QI := ⟨((471409985271 : Rat) / 1099511627776), ((471409985289 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G009082P07LogValue_exact : logI q11EdgeS004G009082P07LogArgument = q11EdgeS004G009082P07LogValue := by
  refine q11LogI082_exact q11EdgeS004G009082P07LogArgument q11EdgeS004G009082P07LogK q11EdgeS004G009082P07LogPositive q11EdgeS004G009082P07LogValue q11EdgeS004G009082P07LogK_exact q11EdgeS004G009082P07LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G009082P07LogArgument = N3.frac (176600865217482242422454710267092338249) (115024747801966181890455198576000390625) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (115024747801966181890455198576000390625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 115024747801966181890455198576000390624 rfl
  have hInt7 : (0 : Int) * 115024747801966181890455198576000390625 < (176600865217482242422454710267092338249 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 176600865217482242422454710267092338248 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G009082P07LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G009082P07LogPositive.lo = N3.frac (471409985271) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G009082P07LogPositive.hi = N3.frac (471409985289) (1099511627776) := rfl
  have hBridge11 : q11EdgeS004G009082P07LogValue.lo = N3.frac (471409985271) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G009082P07LogValue.hi = N3.frac (471409985289) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (471409985271 : Int) * 1099511627776 = (471409985271 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G009082P07LogPositive.lo = q11EdgeS004G009082P07LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (471409985289 : Int) * 1099511627776 = (471409985289 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS004G009082P07LogPositive.hi = q11EdgeS004G009082P07LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G009082P07AtanMagnitude : Rat := ((11290329024420297443 : Rat) / 7009232178906250000)
def q11EdgeS004G009082P07AtanReduced : Rat := ((7009232178906250000 : Rat) / 11290329024420297443)
def q11EdgeS004G009082P07AtanRatio : Rat := ((2728135333392202557 : Rat) / 29589890227746844886)
def q11EdgeS004G009082P07AtanDown : Rat := ((25343254893 : Rat) / 274877906944)
def q11EdgeS004G009082P07AtanUp : Rat := ((101373019573 : Rat) / 1099511627776)
def q11EdgeS004G009082P07AtanIndex : Nat := 2
theorem q11EdgeS004G009082P07AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G009082P07AtanArgument = q11EdgeS004G009082P07AtanMagnitude := by
  have hBridge1 : q11EdgeS004G009082P07AtanArgument = N3.frac (11290329024420297443) (7009232178906250000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (7009232178906250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7009232178906249999 rfl
  have hInt5 : (0 : Int) * 7009232178906250000 ≤ (11290329024420297443 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11290329024420297443 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G009082P07AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G009082P07AtanMagnitude = N3.frac (11290329024420297443) (7009232178906250000) := rfl
  have hInt8 : (7009232178906250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (7009232178906250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (11290329024420297443 : Int) * 7009232178906250000 = (11290329024420297443 : Int) * 7009232178906250000 := rfl
  have hBridge11 : q11EdgeS004G009082P07AtanArgument = q11EdgeS004G009082P07AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G009082P07AtanReduced_exact : q11AtanPArg082 q11EdgeS004G009082P07AtanMagnitude = q11EdgeS004G009082P07AtanReduced := by
  have hBridge1 : q11EdgeS004G009082P07AtanMagnitude = N3.frac (11290329024420297443) (7009232178906250000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (7009232178906250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7009232178906249999 rfl
  have hInt5 : (1 : Int) * 7009232178906250000 < (11290329024420297443 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4281096845514047442 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G009082P07AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (7009232178906250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (11290329024420297443 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (11290329024420297443 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 7009232178906250000 * (11290329024420297443 : Int) = (7009232178906250000 : Int) * 1 * (11290329024420297443 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G009082P07AtanMagnitude) = N3.frac (7009232178906250000) (11290329024420297443) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G009082P07AtanReduced = N3.frac (7009232178906250000) (11290329024420297443) := rfl
  have hInt14 : (11290329024420297443 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11290329024420297443 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7009232178906250000 : Int) * 11290329024420297443 = (7009232178906250000 : Int) * 11290329024420297443 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G009082P07AtanMagnitude) = q11EdgeS004G009082P07AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G009082P07AtanIndex_exact : atIdx q11EdgeS004G009082P07AtanReduced = q11EdgeS004G009082P07AtanIndex := by
  have hBridge1 : q11EdgeS004G009082P07AtanReduced = N3.frac (7009232178906250000) (11290329024420297443) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (11290329024420297443 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11290329024420297442 rfl
  have hInt12 : (1 : Int) * 11290329024420297443 ≤ (7009232178906250000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 44783528406829702557 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G009082P07AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (11290329024420297443 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11290329024420297442 rfl
  have hInt24 : (3 : Int) * 11290329024420297443 ≤ (7009232178906250000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 22202870357989107671 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G009082P07AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (11290329024420297443 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11290329024420297442 rfl
  have hInt35 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt36 : (7009232178906250000 : Int) * 8 < (5 : Int) * 11290329024420297443 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 377787690851487214 rfl
  have hBridge37 : q11EdgeS004G009082P07AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS004G009082P07AtanIndex]
theorem q11EdgeS004G009082P07AtanRatio_exact : (q11EdgeS004G009082P07AtanReduced - (q11EdgeS004G009082P07AtanIndex : Rat) / 4) / (1 + q11EdgeS004G009082P07AtanReduced * ((q11EdgeS004G009082P07AtanIndex : Rat) / 4)) = q11EdgeS004G009082P07AtanRatio := by
  have hBridge1 : q11EdgeS004G009082P07AtanReduced = N3.frac (7009232178906250000) (11290329024420297443) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS004G009082P07AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS004G009082P07AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G009082P07AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G009082P07AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (11290329024420297443 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (22580658048840594886 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((7009232178906250000 : Int) * 2 - (1 : Int) * 11290329024420297443) * (22580658048840594886 : Int) = (2728135333392202557 : Int) * 11290329024420297443 * 2 := rfl
  have hBridge16 : (q11EdgeS004G009082P07AtanReduced - ((q11EdgeS004G009082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (2728135333392202557) (22580658048840594886) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (11290329024420297443 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11290329024420297443 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7009232178906250000 : Int) * (1 : Int) * (11290329024420297443 : Int) = (3504616089453125000 : Int) * 11290329024420297443 * 2 := rfl
  have hBridge22 : (q11EdgeS004G009082P07AtanReduced * ((q11EdgeS004G009082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (3504616089453125000) (11290329024420297443) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (11290329024420297443 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (11290329024420297443 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 11290329024420297443 + (3504616089453125000 : Int) * 1) * (11290329024420297443 : Int) = (14794945113873422443 : Int) * 1 * 11290329024420297443 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G009082P07AtanReduced * ((q11EdgeS004G009082P07AtanIndex : Rat) / (4 : Rat)))) = N3.frac (14794945113873422443) (11290329024420297443) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (22580658048840594886 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (11290329024420297443 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (29589890227746844886 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (14794945113873422443 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (2728135333392202557 : Int) * 11290329024420297443 * (29589890227746844886 : Int) = (2728135333392202557 : Int) * 22580658048840594886 * (14794945113873422443 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G009082P07AtanReduced - ((q11EdgeS004G009082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G009082P07AtanReduced * ((q11EdgeS004G009082P07AtanIndex : Rat) / (4 : Rat))))) = N3.frac (2728135333392202557) (29589890227746844886) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G009082P07AtanRatio = N3.frac (2728135333392202557) (29589890227746844886) := rfl
  have hInt35 : (29589890227746844886 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (29589890227746844886 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (2728135333392202557 : Int) * 29589890227746844886 = (2728135333392202557 : Int) * 29589890227746844886 := rfl
  have hBridge38 : ((q11EdgeS004G009082P07AtanReduced - ((q11EdgeS004G009082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G009082P07AtanReduced * ((q11EdgeS004G009082P07AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G009082P07AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G009082P07AtanDown_exact : rdn q11EdgeS004G009082P07AtanRatio = q11EdgeS004G009082P07AtanDown := by
  have hBridge1 : q11EdgeS004G009082P07AtanRatio = N3.frac (2728135333392202557) (29589890227746844886) := rfl
  have hInt2 : 0 < (29589890227746844886 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (101373019572 : Int) * 29589890227746844886 ≤ (2728135333392202557 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 20568637183253314440 rfl
  have hInt4 : (2728135333392202557 : Int) * 1099511627776 < ((101373019572 : Int)+1) * 29589890227746844886 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9021253044493530445 rfl
  have hBridge5 : (rdn q11EdgeS004G009082P07AtanRatio) = N3.frac (101373019572) 1099511627776 := root129_rdn_cert (101373019572 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G009082P07AtanDown = N3.frac (25343254893) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (101373019572 : Int) * 274877906944 = (25343254893 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G009082P07AtanRatio) = q11EdgeS004G009082P07AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G009082P07AtanUp_exact : rup q11EdgeS004G009082P07AtanRatio = q11EdgeS004G009082P07AtanUp := by
  have hBridge1 : q11EdgeS004G009082P07AtanRatio = N3.frac (2728135333392202557) (29589890227746844886) := rfl
  have hInt2 : 0 < (29589890227746844886 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((101373019573 : Int)-1) * 29589890227746844886 < (2728135333392202557 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20568637183253314439 rfl
  have hInt4 : (2728135333392202557 : Int) * 1099511627776 ≤ (101373019573 : Int) * 29589890227746844886 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9021253044493530446 rfl
  have hBridge5 : (rup q11EdgeS004G009082P07AtanRatio) = N3.frac (101373019573) 1099511627776 := root129_rup_cert (101373019573 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G009082P07AtanUp = N3.frac (101373019573) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (101373019573 : Int) * 1099511627776 = (101373019573 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G009082P07AtanRatio) = q11EdgeS004G009082P07AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G009082P07AtanH0 : Rat := ((85948901587417327725301667168981100911340721221058003740672595292702482500536645839793132084854003070619375852742127 : Rat) / (35 * 2 ^ 380))
def q11EdgeS004G009082P07AtanH1 : Rat := ((1134957115716571056116127568851505263244876804407677233142731320337049454238668176702948961851 : Rat) / (105 * 2 ^ 304))
def q11EdgeS004G009082P07AtanH2 : Rat := ((3001300529041697655246904385415385618716144702866738988255173079765247 : Rat) / (35 * 2 ^ 228))
def q11EdgeS004G009082P07AtanH3 : Rat := ((5671508238114943603331525005890994844137349061 : Rat) / (7 * 2 ^ 152))
def q11EdgeS004G009082P07AtanH4 : Rat := ((75032361442537585603405 : Rat) / (9 * 2 ^ 76))
def q11EdgeS004G009082P07AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G009082P07AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G009082P07AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G009082P07AtanP1 : Rat := ((642280568571568441449 : Rat) / (1 * 2 ^ 76))
def q11EdgeS004G009082P07AtanP2 : Rat := ((412524328764617230776167409324438941219601 : Rat) / (1 * 2 ^ 152))
def q11EdgeS004G009082P07AtanP3 : Rat := ((264956360428542980937291034695773502168921538632619066819641849 : Rat) / (1 * 2 ^ 228))
def q11EdgeS004G009082P07AtanP4 : Rat := ((170176321822698003190958267493945066077588002282595422525962642947313712813306599201 : Rat) / (1 * 2 ^ 304))
def q11EdgeS004G009082P07AtanP5 : Rat := ((109300944737700683817677433106367419281426174638440978667979801170767940107712411146933860181502078682249 : Rat) / (1 * 2 ^ 380))
def q11EdgeS004G009082P07AtanP6 : Rat := ((70201872931539976849037128137871096188393935773482136565393751368919368565160245637923571199774619188242002609598828632138801 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS004G009082P07AtanH6_exact : hsum (-q11EdgeS004G009082P07AtanDown ^ 2) 6 0 = q11EdgeS004G009082P07AtanH6 := by
  have hBridge1 : q11EdgeS004G009082P07AtanDown = N3.frac (25343254893) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (25343254893 : Int) * (25343254893 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (642280568571568441449 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G009082P07AtanDown * q11EdgeS004G009082P07AtanDown) = N3.frac (642280568571568441449) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G009082P07AtanDown ^ 2) = (q11EdgeS004G009082P07AtanDown * q11EdgeS004G009082P07AtanDown) := pow_two q11EdgeS004G009082P07AtanDown
  have hBridge8 : (q11EdgeS004G009082P07AtanDown ^ 2) = N3.frac (642280568571568441449) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G009082P07AtanDown ^ 2)) = N3.frac (-642280568571568441449) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (642280568571568441449) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G009082P07AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G009082P07AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G009082P07AtanH5_exact : hsum (-q11EdgeS004G009082P07AtanDown ^ 2) 5 1 = q11EdgeS004G009082P07AtanH5 := by
  have hBridge1 : q11EdgeS004G009082P07AtanDown = N3.frac (25343254893) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (25343254893 : Int) * (25343254893 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (642280568571568441449 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G009082P07AtanDown * q11EdgeS004G009082P07AtanDown) = N3.frac (642280568571568441449) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G009082P07AtanDown ^ 2) = (q11EdgeS004G009082P07AtanDown * q11EdgeS004G009082P07AtanDown) := pow_two q11EdgeS004G009082P07AtanDown
  have hBridge8 : (q11EdgeS004G009082P07AtanDown ^ 2) = N3.frac (642280568571568441449) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G009082P07AtanDown ^ 2)) = N3.frac (-642280568571568441449) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (642280568571568441449) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G009082P07AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G009082P07AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-642280568571568441449 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G009082P07AtanDown ^ 2)) * q11EdgeS004G009082P07AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G009082P07AtanDown ^ 2)) * q11EdgeS004G009082P07AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G009082P07AtanDown ^ 2)) * q11EdgeS004G009082P07AtanH6)) = q11EdgeS004G009082P07AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G009082P07AtanDown ^ 2) 5 0 q11EdgeS004G009082P07AtanH6 q11EdgeS004G009082P07AtanH5 q11EdgeS004G009082P07AtanH6_exact hBridge33
private theorem root158SharedFracBridge_6ba51bbbcb30c1b7 : q11EdgeS004G009082P07AtanH4 = N3.frac (75032361442537585603405) (((9 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS004G009082P07AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G009082P07AtanH4_exact : hsum (-q11EdgeS004G009082P07AtanDown ^ 2) 4 2 = q11EdgeS004G009082P07AtanH4 := by
  have hBridge1 : q11EdgeS004G009082P07AtanDown = N3.frac (25343254893) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (25343254893 : Int) * (25343254893 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (642280568571568441449 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G009082P07AtanDown * q11EdgeS004G009082P07AtanDown) = N3.frac (642280568571568441449) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G009082P07AtanDown ^ 2) = (q11EdgeS004G009082P07AtanDown * q11EdgeS004G009082P07AtanDown) := pow_two q11EdgeS004G009082P07AtanDown
  have hBridge8 : (q11EdgeS004G009082P07AtanDown ^ 2) = N3.frac (642280568571568441449) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G009082P07AtanDown ^ 2)) = N3.frac (-642280568571568441449) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (642280568571568441449) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G009082P07AtanH4 = N3.frac (75032361442537585603405) (((9 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_6ba51bbbcb30c1b7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G009082P07AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-642280568571568441449 : Int) * (1 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (-58389142597415312859 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G009082P07AtanDown ^ 2)) * q11EdgeS004G009082P07AtanH5) = N3.frac (-58389142597415312859) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 76 : Nat) : Int) + (-58389142597415312859 : Int) * 9) * (((9 * 2 ^ 76 : Nat) : Int) : Int) = (75032361442537585603405 : Int) * 9 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G009082P07AtanDown ^ 2)) * q11EdgeS004G009082P07AtanH5)) = N3.frac (75032361442537585603405) (((9 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (75032361442537585603405 : Int) * ((9 * 2 ^ 76 : Nat) : Int) = (75032361442537585603405 : Int) * ((9 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G009082P07AtanDown ^ 2)) * q11EdgeS004G009082P07AtanH5)) = q11EdgeS004G009082P07AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G009082P07AtanDown ^ 2) 4 1 q11EdgeS004G009082P07AtanH5 q11EdgeS004G009082P07AtanH4 q11EdgeS004G009082P07AtanH5_exact hBridge33
private theorem root158SharedFracBridge_ad09be19a6c9b71a : q11EdgeS004G009082P07AtanH3 = N3.frac (5671508238114943603331525005890994844137349061) (((7 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS004G009082P07AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G009082P07AtanH3_exact : hsum (-q11EdgeS004G009082P07AtanDown ^ 2) 3 3 = q11EdgeS004G009082P07AtanH3 := by
  have hBridge1 : q11EdgeS004G009082P07AtanDown = N3.frac (25343254893) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (25343254893 : Int) * (25343254893 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (642280568571568441449 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G009082P07AtanDown * q11EdgeS004G009082P07AtanDown) = N3.frac (642280568571568441449) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G009082P07AtanDown ^ 2) = (q11EdgeS004G009082P07AtanDown * q11EdgeS004G009082P07AtanDown) := pow_two q11EdgeS004G009082P07AtanDown
  have hBridge8 : (q11EdgeS004G009082P07AtanDown ^ 2) = N3.frac (642280568571568441449) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G009082P07AtanDown ^ 2)) = N3.frac (-642280568571568441449) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (642280568571568441449) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G009082P07AtanH3 = N3.frac (5671508238114943603331525005890994844137349061) (((7 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_ad09be19a6c9b71a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G009082P07AtanH4 = N3.frac (75032361442537585603405) (((9 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_6ba51bbbcb30c1b7
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-642280568571568441449 : Int) * (75032361442537585603405 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (-5354647529842274414516981700997957341948205 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((9 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G009082P07AtanDown ^ 2)) * q11EdgeS004G009082P07AtanH4) = N3.frac (-5354647529842274414516981700997957341948205) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((7 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 152 : Nat) : Int) + (-5354647529842274414516981700997957341948205 : Int) * 7) * (((7 * 2 ^ 152 : Nat) : Int) : Int) = (5671508238114943603331525005890994844137349061 : Int) * 7 * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G009082P07AtanDown ^ 2)) * q11EdgeS004G009082P07AtanH4)) = N3.frac (5671508238114943603331525005890994844137349061) (((7 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((7 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt31 : (((7 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt32 : (5671508238114943603331525005890994844137349061 : Int) * ((7 * 2 ^ 152 : Nat) : Int) = (5671508238114943603331525005890994844137349061 : Int) * ((7 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G009082P07AtanDown ^ 2)) * q11EdgeS004G009082P07AtanH4)) = q11EdgeS004G009082P07AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G009082P07AtanDown ^ 2) 3 2 q11EdgeS004G009082P07AtanH4 q11EdgeS004G009082P07AtanH3 q11EdgeS004G009082P07AtanH4_exact hBridge33
private theorem root158SharedFracBridge_00913785db149341 : q11EdgeS004G009082P07AtanH2 = N3.frac (3001300529041697655246904385415385618716144702866738988255173079765247) (((35 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS004G009082P07AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G009082P07AtanH2_exact : hsum (-q11EdgeS004G009082P07AtanDown ^ 2) 2 4 = q11EdgeS004G009082P07AtanH2 := by
  have hBridge1 : q11EdgeS004G009082P07AtanDown = N3.frac (25343254893) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (25343254893 : Int) * (25343254893 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (642280568571568441449 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G009082P07AtanDown * q11EdgeS004G009082P07AtanDown) = N3.frac (642280568571568441449) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G009082P07AtanDown ^ 2) = (q11EdgeS004G009082P07AtanDown * q11EdgeS004G009082P07AtanDown) := pow_two q11EdgeS004G009082P07AtanDown
  have hBridge8 : (q11EdgeS004G009082P07AtanDown ^ 2) = N3.frac (642280568571568441449) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G009082P07AtanDown ^ 2)) = N3.frac (-642280568571568441449) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (642280568571568441449) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G009082P07AtanH2 = N3.frac (3001300529041697655246904385415385618716144702866738988255173079765247) (((35 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_00913785db149341
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G009082P07AtanH3 = N3.frac (5671508238114943603331525005890994844137349061) (((7 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_ad09be19a6c9b71a
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((7 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt22 : (((7 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt23 : (-642280568571568441449 : Int) * (5671508238114943603331525005890994844137349061 : Int) * (((7 * 2 ^ 228 : Nat) : Int) : Int) = (-3642699535834800351160260866162603346243094491561025925686253629389 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((7 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G009082P07AtanDown ^ 2)) * q11EdgeS004G009082P07AtanH3) = N3.frac (-3642699535834800351160260866162603346243094491561025925686253629389) (((7 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((7 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt27 : (((35 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt28 : ((1 : Int) * ((7 * 2 ^ 228 : Nat) : Int) + (-3642699535834800351160260866162603346243094491561025925686253629389 : Int) * 5) * (((35 * 2 ^ 228 : Nat) : Int) : Int) = (3001300529041697655246904385415385618716144702866738988255173079765247 : Int) * 5 * ((7 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G009082P07AtanDown ^ 2)) * q11EdgeS004G009082P07AtanH3)) = N3.frac (3001300529041697655246904385415385618716144702866738988255173079765247) (((35 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((35 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt31 : (((35 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt32 : (3001300529041697655246904385415385618716144702866738988255173079765247 : Int) * ((35 * 2 ^ 228 : Nat) : Int) = (3001300529041697655246904385415385618716144702866738988255173079765247 : Int) * ((35 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G009082P07AtanDown ^ 2)) * q11EdgeS004G009082P07AtanH3)) = q11EdgeS004G009082P07AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G009082P07AtanDown ^ 2) 2 3 q11EdgeS004G009082P07AtanH3 q11EdgeS004G009082P07AtanH2 q11EdgeS004G009082P07AtanH3_exact hBridge33
private theorem root158SharedFracBridge_aba41d4e3c4b5d32 : q11EdgeS004G009082P07AtanH1 = N3.frac (1134957115716571056116127568851505263244876804407677233142731320337049454238668176702948961851) (((105 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS004G009082P07AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G009082P07AtanH1_exact : hsum (-q11EdgeS004G009082P07AtanDown ^ 2) 1 5 = q11EdgeS004G009082P07AtanH1 := by
  have hBridge1 : q11EdgeS004G009082P07AtanDown = N3.frac (25343254893) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (25343254893 : Int) * (25343254893 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (642280568571568441449 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G009082P07AtanDown * q11EdgeS004G009082P07AtanDown) = N3.frac (642280568571568441449) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G009082P07AtanDown ^ 2) = (q11EdgeS004G009082P07AtanDown * q11EdgeS004G009082P07AtanDown) := pow_two q11EdgeS004G009082P07AtanDown
  have hBridge8 : (q11EdgeS004G009082P07AtanDown ^ 2) = N3.frac (642280568571568441449) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G009082P07AtanDown ^ 2)) = N3.frac (-642280568571568441449) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (642280568571568441449) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G009082P07AtanH1 = N3.frac (1134957115716571056116127568851505263244876804407677233142731320337049454238668176702948961851) (((105 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_aba41d4e3c4b5d32
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G009082P07AtanH2 = N3.frac (3001300529041697655246904385415385618716144702866738988255173079765247) (((35 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_00913785db149341
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((35 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt22 : (((35 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt23 : (-642280568571568441449 : Int) * (3001300529041697655246904385415385618716144702866738988255173079765247 : Int) * (((35 * 2 ^ 304 : Nat) : Int) : Int) = (-1927677010247050731400672219248835647981832015082355737835777100468024542933459586584522903 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((35 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G009082P07AtanDown ^ 2)) * q11EdgeS004G009082P07AtanH2) = N3.frac (-1927677010247050731400672219248835647981832015082355737835777100468024542933459586584522903) (((35 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((35 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt27 : (((105 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt28 : ((1 : Int) * ((35 * 2 ^ 304 : Nat) : Int) + (-1927677010247050731400672219248835647981832015082355737835777100468024542933459586584522903 : Int) * 3) * (((105 * 2 ^ 304 : Nat) : Int) : Int) = (1134957115716571056116127568851505263244876804407677233142731320337049454238668176702948961851 : Int) * 3 * ((35 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G009082P07AtanDown ^ 2)) * q11EdgeS004G009082P07AtanH2)) = N3.frac (1134957115716571056116127568851505263244876804407677233142731320337049454238668176702948961851) (((105 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((105 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt31 : (((105 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt32 : (1134957115716571056116127568851505263244876804407677233142731320337049454238668176702948961851 : Int) * ((105 * 2 ^ 304 : Nat) : Int) = (1134957115716571056116127568851505263244876804407677233142731320337049454238668176702948961851 : Int) * ((105 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G009082P07AtanDown ^ 2)) * q11EdgeS004G009082P07AtanH2)) = q11EdgeS004G009082P07AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G009082P07AtanDown ^ 2) 1 4 q11EdgeS004G009082P07AtanH2 q11EdgeS004G009082P07AtanH1 q11EdgeS004G009082P07AtanH2_exact hBridge33
private theorem root158SharedFracBridge_98d75671b024c075 : q11EdgeS004G009082P07AtanH0 = N3.frac (85948901587417327725301667168981100911340721221058003740672595292702482500536645839793132084854003070619375852742127) (((35 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS004G009082P07AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G009082P07AtanH0_exact : hsum (-q11EdgeS004G009082P07AtanDown ^ 2) 0 6 = q11EdgeS004G009082P07AtanH0 := by
  have hBridge1 : q11EdgeS004G009082P07AtanDown = N3.frac (25343254893) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (25343254893 : Int) * (25343254893 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (642280568571568441449 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G009082P07AtanDown * q11EdgeS004G009082P07AtanDown) = N3.frac (642280568571568441449) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G009082P07AtanDown ^ 2) = (q11EdgeS004G009082P07AtanDown * q11EdgeS004G009082P07AtanDown) := pow_two q11EdgeS004G009082P07AtanDown
  have hBridge8 : (q11EdgeS004G009082P07AtanDown ^ 2) = N3.frac (642280568571568441449) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G009082P07AtanDown ^ 2)) = N3.frac (-642280568571568441449) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (642280568571568441449) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G009082P07AtanH0 = N3.frac (85948901587417327725301667168981100911340721221058003740672595292702482500536645839793132084854003070619375852742127) (((35 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_98d75671b024c075
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G009082P07AtanH1 = N3.frac (1134957115716571056116127568851505263244876804407677233142731320337049454238668176702948961851) (((105 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_aba41d4e3c4b5d32
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((105 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt22 : (((35 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt23 : (-642280568571568441449 : Int) * (1134957115716571056116127568851505263244876804407677233142731320337049454238668176702948961851 : Int) * (((35 * 2 ^ 380 : Nat) : Int) : Int) = (-242986967195595551558733050083054287271208433085160845464296529085033874613502372675575347706749893645122876054033 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((105 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G009082P07AtanDown ^ 2)) * q11EdgeS004G009082P07AtanH1) = N3.frac (-242986967195595551558733050083054287271208433085160845464296529085033874613502372675575347706749893645122876054033) (((35 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((35 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt27 : (((35 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt28 : ((1 : Int) * ((35 * 2 ^ 380 : Nat) : Int) + (-242986967195595551558733050083054287271208433085160845464296529085033874613502372675575347706749893645122876054033 : Int) * 1) * (((35 * 2 ^ 380 : Nat) : Int) : Int) = (85948901587417327725301667168981100911340721221058003740672595292702482500536645839793132084854003070619375852742127 : Int) * 1 * ((35 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G009082P07AtanDown ^ 2)) * q11EdgeS004G009082P07AtanH1)) = N3.frac (85948901587417327725301667168981100911340721221058003740672595292702482500536645839793132084854003070619375852742127) (((35 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((35 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt31 : (((35 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt32 : (85948901587417327725301667168981100911340721221058003740672595292702482500536645839793132084854003070619375852742127 : Int) * ((35 * 2 ^ 380 : Nat) : Int) = (85948901587417327725301667168981100911340721221058003740672595292702482500536645839793132084854003070619375852742127 : Int) * ((35 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G009082P07AtanDown ^ 2)) * q11EdgeS004G009082P07AtanH1)) = q11EdgeS004G009082P07AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G009082P07AtanDown ^ 2) 0 5 q11EdgeS004G009082P07AtanH1 q11EdgeS004G009082P07AtanH0 q11EdgeS004G009082P07AtanH1_exact hBridge33
theorem q11EdgeS004G009082P07AtanP0_exact : (q11EdgeS004G009082P07AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G009082P07AtanP0 := by
  have hBridge1 : q11EdgeS004G009082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G009082P07AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_cfe0f7870268a441 : q11EdgeS004G009082P07AtanP1 = N3.frac (642280568571568441449) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS004G009082P07AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G009082P07AtanP1_exact : (q11EdgeS004G009082P07AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G009082P07AtanP1 := by
  have hBridge1 : q11EdgeS004G009082P07AtanP1 = N3.frac (642280568571568441449) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_cfe0f7870268a441
  have hBridge2 : q11EdgeS004G009082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G009082P07AtanDown = N3.frac (25343254893) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (25343254893 : Int) * (25343254893 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (642280568571568441449 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G009082P07AtanDown * q11EdgeS004G009082P07AtanDown) = N3.frac (642280568571568441449) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G009082P07AtanDown ^ 2) = (q11EdgeS004G009082P07AtanDown * q11EdgeS004G009082P07AtanDown) := pow_two q11EdgeS004G009082P07AtanDown
  have hBridge10 : (q11EdgeS004G009082P07AtanDown ^ 2) = N3.frac (642280568571568441449) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (642280568571568441449 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (642280568571568441449 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G009082P07AtanP0 * (q11EdgeS004G009082P07AtanDown ^ 2)) = N3.frac (642280568571568441449) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (642280568571568441449 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (642280568571568441449 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G009082P07AtanP0 * (q11EdgeS004G009082P07AtanDown ^ 2)) = q11EdgeS004G009082P07AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G009082P07AtanDown ^ 2) 0 q11EdgeS004G009082P07AtanP0 q11EdgeS004G009082P07AtanP1 q11EdgeS004G009082P07AtanP0_exact hBridge19
private theorem root158SharedFracBridge_887df2773ed14617 : q11EdgeS004G009082P07AtanP2 = N3.frac (412524328764617230776167409324438941219601) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS004G009082P07AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G009082P07AtanP2_exact : (q11EdgeS004G009082P07AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G009082P07AtanP2 := by
  have hBridge1 : q11EdgeS004G009082P07AtanP2 = N3.frac (412524328764617230776167409324438941219601) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_887df2773ed14617
  have hBridge2 : q11EdgeS004G009082P07AtanP1 = N3.frac (642280568571568441449) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_cfe0f7870268a441
  have hBridge3 : q11EdgeS004G009082P07AtanDown = N3.frac (25343254893) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (25343254893 : Int) * (25343254893 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (642280568571568441449 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G009082P07AtanDown * q11EdgeS004G009082P07AtanDown) = N3.frac (642280568571568441449) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G009082P07AtanDown ^ 2) = (q11EdgeS004G009082P07AtanDown * q11EdgeS004G009082P07AtanDown) := pow_two q11EdgeS004G009082P07AtanDown
  have hBridge10 : (q11EdgeS004G009082P07AtanDown ^ 2) = N3.frac (642280568571568441449) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (642280568571568441449 : Int) * (642280568571568441449 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (412524328764617230776167409324438941219601 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G009082P07AtanP1 * (q11EdgeS004G009082P07AtanDown ^ 2)) = N3.frac (412524328764617230776167409324438941219601) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (412524328764617230776167409324438941219601 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (412524328764617230776167409324438941219601 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G009082P07AtanP1 * (q11EdgeS004G009082P07AtanDown ^ 2)) = q11EdgeS004G009082P07AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G009082P07AtanDown ^ 2) 1 q11EdgeS004G009082P07AtanP1 q11EdgeS004G009082P07AtanP2 q11EdgeS004G009082P07AtanP1_exact hBridge19
private theorem root158SharedFracBridge_7afa7ed0bd9d8022 : q11EdgeS004G009082P07AtanP3 = N3.frac (264956360428542980937291034695773502168921538632619066819641849) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS004G009082P07AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G009082P07AtanP3_exact : (q11EdgeS004G009082P07AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G009082P07AtanP3 := by
  have hBridge1 : q11EdgeS004G009082P07AtanP3 = N3.frac (264956360428542980937291034695773502168921538632619066819641849) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_7afa7ed0bd9d8022
  have hBridge2 : q11EdgeS004G009082P07AtanP2 = N3.frac (412524328764617230776167409324438941219601) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_887df2773ed14617
  have hBridge3 : q11EdgeS004G009082P07AtanDown = N3.frac (25343254893) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (25343254893 : Int) * (25343254893 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (642280568571568441449 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G009082P07AtanDown * q11EdgeS004G009082P07AtanDown) = N3.frac (642280568571568441449) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G009082P07AtanDown ^ 2) = (q11EdgeS004G009082P07AtanDown * q11EdgeS004G009082P07AtanDown) := pow_two q11EdgeS004G009082P07AtanDown
  have hBridge10 : (q11EdgeS004G009082P07AtanDown ^ 2) = N3.frac (642280568571568441449) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (412524328764617230776167409324438941219601 : Int) * (642280568571568441449 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (264956360428542980937291034695773502168921538632619066819641849 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G009082P07AtanP2 * (q11EdgeS004G009082P07AtanDown ^ 2)) = N3.frac (264956360428542980937291034695773502168921538632619066819641849) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (264956360428542980937291034695773502168921538632619066819641849 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (264956360428542980937291034695773502168921538632619066819641849 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G009082P07AtanP2 * (q11EdgeS004G009082P07AtanDown ^ 2)) = q11EdgeS004G009082P07AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G009082P07AtanDown ^ 2) 2 q11EdgeS004G009082P07AtanP2 q11EdgeS004G009082P07AtanP3 q11EdgeS004G009082P07AtanP2_exact hBridge19
private theorem root158SharedFracBridge_ce306f96d2ce4594 : q11EdgeS004G009082P07AtanP4 = N3.frac (170176321822698003190958267493945066077588002282595422525962642947313712813306599201) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS004G009082P07AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G009082P07AtanP4_exact : (q11EdgeS004G009082P07AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G009082P07AtanP4 := by
  have hBridge1 : q11EdgeS004G009082P07AtanP4 = N3.frac (170176321822698003190958267493945066077588002282595422525962642947313712813306599201) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_ce306f96d2ce4594
  have hBridge2 : q11EdgeS004G009082P07AtanP3 = N3.frac (264956360428542980937291034695773502168921538632619066819641849) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_7afa7ed0bd9d8022
  have hBridge3 : q11EdgeS004G009082P07AtanDown = N3.frac (25343254893) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (25343254893 : Int) * (25343254893 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (642280568571568441449 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G009082P07AtanDown * q11EdgeS004G009082P07AtanDown) = N3.frac (642280568571568441449) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G009082P07AtanDown ^ 2) = (q11EdgeS004G009082P07AtanDown * q11EdgeS004G009082P07AtanDown) := pow_two q11EdgeS004G009082P07AtanDown
  have hBridge10 : (q11EdgeS004G009082P07AtanDown ^ 2) = N3.frac (642280568571568441449) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (264956360428542980937291034695773502168921538632619066819641849 : Int) * (642280568571568441449 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (170176321822698003190958267493945066077588002282595422525962642947313712813306599201 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G009082P07AtanP3 * (q11EdgeS004G009082P07AtanDown ^ 2)) = N3.frac (170176321822698003190958267493945066077588002282595422525962642947313712813306599201) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (170176321822698003190958267493945066077588002282595422525962642947313712813306599201 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (170176321822698003190958267493945066077588002282595422525962642947313712813306599201 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G009082P07AtanP3 * (q11EdgeS004G009082P07AtanDown ^ 2)) = q11EdgeS004G009082P07AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G009082P07AtanDown ^ 2) 3 q11EdgeS004G009082P07AtanP3 q11EdgeS004G009082P07AtanP4 q11EdgeS004G009082P07AtanP3_exact hBridge19
private theorem root158SharedFracBridge_2bc2474ba1502b10 : q11EdgeS004G009082P07AtanP5 = N3.frac (109300944737700683817677433106367419281426174638440978667979801170767940107712411146933860181502078682249) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS004G009082P07AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G009082P07AtanP5_exact : (q11EdgeS004G009082P07AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G009082P07AtanP5 := by
  have hBridge1 : q11EdgeS004G009082P07AtanP5 = N3.frac (109300944737700683817677433106367419281426174638440978667979801170767940107712411146933860181502078682249) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_2bc2474ba1502b10
  have hBridge2 : q11EdgeS004G009082P07AtanP4 = N3.frac (170176321822698003190958267493945066077588002282595422525962642947313712813306599201) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_ce306f96d2ce4594
  have hBridge3 : q11EdgeS004G009082P07AtanDown = N3.frac (25343254893) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (25343254893 : Int) * (25343254893 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (642280568571568441449 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G009082P07AtanDown * q11EdgeS004G009082P07AtanDown) = N3.frac (642280568571568441449) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G009082P07AtanDown ^ 2) = (q11EdgeS004G009082P07AtanDown * q11EdgeS004G009082P07AtanDown) := pow_two q11EdgeS004G009082P07AtanDown
  have hBridge10 : (q11EdgeS004G009082P07AtanDown ^ 2) = N3.frac (642280568571568441449) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (170176321822698003190958267493945066077588002282595422525962642947313712813306599201 : Int) * (642280568571568441449 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (109300944737700683817677433106367419281426174638440978667979801170767940107712411146933860181502078682249 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G009082P07AtanP4 * (q11EdgeS004G009082P07AtanDown ^ 2)) = N3.frac (109300944737700683817677433106367419281426174638440978667979801170767940107712411146933860181502078682249) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (109300944737700683817677433106367419281426174638440978667979801170767940107712411146933860181502078682249 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (109300944737700683817677433106367419281426174638440978667979801170767940107712411146933860181502078682249 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G009082P07AtanP4 * (q11EdgeS004G009082P07AtanDown ^ 2)) = q11EdgeS004G009082P07AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G009082P07AtanDown ^ 2) 4 q11EdgeS004G009082P07AtanP4 q11EdgeS004G009082P07AtanP5 q11EdgeS004G009082P07AtanP4_exact hBridge19
private theorem root158SharedFracBridge_1745a3da0fa1cd2c : q11EdgeS004G009082P07AtanP6 = N3.frac (70201872931539976849037128137871096188393935773482136565393751368919368565160245637923571199774619188242002609598828632138801) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS004G009082P07AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G009082P07AtanP6_exact : (q11EdgeS004G009082P07AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G009082P07AtanP6 := by
  have hBridge1 : q11EdgeS004G009082P07AtanP6 = N3.frac (70201872931539976849037128137871096188393935773482136565393751368919368565160245637923571199774619188242002609598828632138801) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_1745a3da0fa1cd2c
  have hBridge2 : q11EdgeS004G009082P07AtanP5 = N3.frac (109300944737700683817677433106367419281426174638440978667979801170767940107712411146933860181502078682249) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_2bc2474ba1502b10
  have hBridge3 : q11EdgeS004G009082P07AtanDown = N3.frac (25343254893) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (25343254893 : Int) * (25343254893 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (642280568571568441449 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G009082P07AtanDown * q11EdgeS004G009082P07AtanDown) = N3.frac (642280568571568441449) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G009082P07AtanDown ^ 2) = (q11EdgeS004G009082P07AtanDown * q11EdgeS004G009082P07AtanDown) := pow_two q11EdgeS004G009082P07AtanDown
  have hBridge10 : (q11EdgeS004G009082P07AtanDown ^ 2) = N3.frac (642280568571568441449) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (109300944737700683817677433106367419281426174638440978667979801170767940107712411146933860181502078682249 : Int) * (642280568571568441449 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (70201872931539976849037128137871096188393935773482136565393751368919368565160245637923571199774619188242002609598828632138801 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G009082P07AtanP5 * (q11EdgeS004G009082P07AtanDown ^ 2)) = N3.frac (70201872931539976849037128137871096188393935773482136565393751368919368565160245637923571199774619188242002609598828632138801) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (70201872931539976849037128137871096188393935773482136565393751368919368565160245637923571199774619188242002609598828632138801 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (70201872931539976849037128137871096188393935773482136565393751368919368565160245637923571199774619188242002609598828632138801 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G009082P07AtanP5 * (q11EdgeS004G009082P07AtanDown ^ 2)) = q11EdgeS004G009082P07AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G009082P07AtanDown ^ 2) 5 q11EdgeS004G009082P07AtanP5 q11EdgeS004G009082P07AtanP6 q11EdgeS004G009082P07AtanP5_exact hBridge19
def q11EdgeS004G009082P07AtanSeries : QI := ⟨((2139566282397503741608381279397529469983219429654781258512177039460236530066106346643538202470214230559980468461919662218719871900765128950021342664393 : Rat) / (455 * 2 ^ 494)), ((2139566282418793825337046253084387091953319435569754880113773939398434655324516202099886152742394381148417074030925840655343611401964552961031489677623 : Rat) / (455 * 2 ^ 494))⟩
def q11EdgeS004G009082P07AtanShifted : QI := ⟨((1233049658866759525002569547108609776105748689986168403827568570545115771909354418418442374613798281777923916991493966755521110689601540355496361460831986545187021433 : Rat) / (43392181396484375 * 2 ^ 494)), ((246609931773757981121881110941494852094189460943703127602450418544071935566947456674609617529132387254481188692366856196408107111850071796205345689735784820600486171 : Rat) / (8678436279296875 * 2 ^ 494))⟩
def q11EdgeS004G009082P07AtanPositive : QI := ⟨((450625123221933461908789584527902588516604428646639909370899025246594361486641956365261497977763698902690128911421528520820004948154102774853132689110852832484378341 : Rat) / (8678436279296875 * 2 ^ 494)), ((2253125616111697690161880770788328805583210029368327176891644368368470102996412306285831516523518034610704071628181463446851646904639957604619693159448671796912004487 : Rat) / (43392181396484375 * 2 ^ 494))⟩
def q11EdgeS004G009082P07AtanValue : QI := ⟨((1116235654013 : Rat) / 1099511627776), ((1116235654015 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_656aed5d39560cb9 : q11EdgeS004G009082P07AtanSeries.lo = N3.frac (2139566282397503741608381279397529469983219429654781258512177039460236530066106346643538202470214230559980468461919662218719871900765128950021342664393) (((455 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G009082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9f037af5313bc56c : q11EdgeS004G009082P07AtanSeries.hi = N3.frac (2139566282418793825337046253084387091953319435569754880113773939398434655324516202099886152742394381148417074030925840655343611401964552961031489677623) (((455 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G009082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G009082P07AtanSeries_exact : atser q11EdgeS004G009082P07AtanRatio = q11EdgeS004G009082P07AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G009082P07AtanRatio q11EdgeS004G009082P07AtanDown q11EdgeS004G009082P07AtanUp q11EdgeS004G009082P07AtanH0 q11EdgeS004G009082P07AtanP6 q11EdgeS004G009082P07AtanSeries
    q11EdgeS004G009082P07AtanDown_exact q11EdgeS004G009082P07AtanUp_exact q11EdgeS004G009082P07AtanH0_exact q11EdgeS004G009082P07AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G009082P07AtanDown = N3.frac (25343254893) (274877906944) := rfl
  have hBridge5 : q11EdgeS004G009082P07AtanUp = N3.frac (101373019573) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G009082P07AtanH0 = N3.frac (85948901587417327725301667168981100911340721221058003740672595292702482500536645839793132084854003070619375852742127) (((35 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_98d75671b024c075
  have hBridge7 : q11EdgeS004G009082P07AtanP6 = N3.frac (70201872931539976849037128137871096188393935773482136565393751368919368565160245637923571199774619188242002609598828632138801) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_1745a3da0fa1cd2c
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt10 : (0 : Int) * 274877906944 ≤ (25343254893 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 25343254893 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G009082P07AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((35 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt14 : (((35 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt15 : (25343254893 : Int) * (85948901587417327725301667168981100911340721221058003740672595292702482500536645839793132084854003070619375852742127 : Int) * (((35 * 2 ^ 418 : Nat) : Int) : Int) = (2178224920703289658107236036381337743495862492275727187937613053762790956824972224805145388817271504510111521620612957559977411 : Int) * 274877906944 * ((35 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G009082P07AtanDown * q11EdgeS004G009082P07AtanH0) = N3.frac (2178224920703289658107236036381337743495862492275727187937613053762790956824972224805145388817271504510111521620612957559977411) (((35 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (25343254893 : Int) * (70201872931539976849037128137871096188393935773482136565393751368919368565160245637923571199774619188242002609598828632138801 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (1779143959670014772304466920018769637079788262602828897159009403851991235511467784592388452168721998239625820703834282498520165498403293 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G009082P07AtanDown * q11EdgeS004G009082P07AtanP6) = N3.frac (1779143959670014772304466920018769637079788262602828897159009403851991235511467784592388452168721998239625820703834282498520165498403293) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1779143959670014772304466920018769637079788262602828897159009403851991235511467784592388452168721998239625820703834282498520165498403293 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (1779143959670014772304466920018769637079788262602828897159009403851991235511467784592388452168721998239625820703834282498520165498403293 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G009082P07AtanDown * q11EdgeS004G009082P07AtanP6) / (13 : Rat)) = N3.frac (1779143959670014772304466920018769637079788262602828897159009403851991235511467784592388452168721998239625820703834282498520165498403293) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((35 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((455 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt32 : ((2178224920703289658107236036381337743495862492275727187937613053762790956824972224805145388817271504510111521620612957559977411 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (1779143959670014772304466920018769637079788262602828897159009403851991235511467784592388452168721998239625820703834282498520165498403293 : Int) * ((35 * 2 ^ 418 : Nat) : Int)) * (((455 * 2 ^ 494 : Nat) : Int) : Int) = (2139566282397503741608381279397529469983219429654781258512177039460236530066106346643538202470214230559980468461919662218719871900765128950021342664393 : Int) * ((35 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G009082P07AtanDown * q11EdgeS004G009082P07AtanH0) - ((q11EdgeS004G009082P07AtanDown * q11EdgeS004G009082P07AtanP6) / (13 : Rat))) = N3.frac (2139566282397503741608381279397529469983219429654781258512177039460236530066106346643538202470214230559980468461919662218719871900765128950021342664393) (((455 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((35 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((455 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt37 : ((2178224920703289658107236036381337743495862492275727187937613053762790956824972224805145388817271504510111521620612957559977411 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (1779143959670014772304466920018769637079788262602828897159009403851991235511467784592388452168721998239625820703834282498520165498403293 : Int) * ((35 * 2 ^ 418 : Nat) : Int)) * (((455 * 2 ^ 494 : Nat) : Int) : Int) = (2139566282397628281685558180431590782667620743529376843690559237483037660724375986030024005215135697751632279001796436026169140300540025361606230894903 : Int) * ((35 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G009082P07AtanDown * q11EdgeS004G009082P07AtanH0) + ((q11EdgeS004G009082P07AtanDown * q11EdgeS004G009082P07AtanP6) / (13 : Rat))) = N3.frac (2139566282397628281685558180431590782667620743529376843690559237483037660724375986030024005215135697751632279001796436026169140300540025361606230894903) (((455 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((101373019573 : Int) * 274877906944 - (25343254893 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge43 : (q11EdgeS004G009082P07AtanUp - q11EdgeS004G009082P07AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((455 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((455 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt47 : ((2139566282397628281685558180431590782667620743529376843690559237483037660724375986030024005215135697751632279001796436026169140300540025361606230894903 : Int) * 1099511627776 + (1 : Int) * ((455 * 2 ^ 494 : Nat) : Int)) * (((455 * 2 ^ 494 : Nat) : Int) : Int) = (2139566282418793825337046253084387091953319435569754880113773939398434655324516202099886152742394381148417074030925840655343611401964552961031489677623 : Int) * ((455 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G009082P07AtanDown * q11EdgeS004G009082P07AtanH0) + ((q11EdgeS004G009082P07AtanDown * q11EdgeS004G009082P07AtanP6) / (13 : Rat))) + (q11EdgeS004G009082P07AtanUp - q11EdgeS004G009082P07AtanDown)) = N3.frac (2139566282418793825337046253084387091953319435569754880113773939398434655324516202099886152742394381148417074030925840655343611401964552961031489677623) (((455 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G009082P07AtanSeries.lo = N3.frac (2139566282397503741608381279397529469983219429654781258512177039460236530066106346643538202470214230559980468461919662218719871900765128950021342664393) (((455 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_656aed5d39560cb9
  have hBridge52 : q11EdgeS004G009082P07AtanSeries.hi = N3.frac (2139566282418793825337046253084387091953319435569754880113773939398434655324516202099886152742394381148417074030925840655343611401964552961031489677623) (((455 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_9f037af5313bc56c
  have hInt53 : (((455 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt54 : (((455 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt55 : (2139566282397503741608381279397529469983219429654781258512177039460236530066106346643538202470214230559980468461919662218719871900765128950021342664393 : Int) * ((455 * 2 ^ 494 : Nat) : Int) = (2139566282397503741608381279397529469983219429654781258512177039460236530066106346643538202470214230559980468461919662218719871900765128950021342664393 : Int) * ((455 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G009082P07AtanDown * q11EdgeS004G009082P07AtanH0) - ((q11EdgeS004G009082P07AtanDown * q11EdgeS004G009082P07AtanP6) / (13 : Rat))) = q11EdgeS004G009082P07AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((455 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt58 : (((455 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt59 : (2139566282418793825337046253084387091953319435569754880113773939398434655324516202099886152742394381148417074030925840655343611401964552961031489677623 : Int) * ((455 * 2 ^ 494 : Nat) : Int) = (2139566282418793825337046253084387091953319435569754880113773939398434655324516202099886152742394381148417074030925840655343611401964552961031489677623 : Int) * ((455 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G009082P07AtanDown * q11EdgeS004G009082P07AtanH0) + ((q11EdgeS004G009082P07AtanDown * q11EdgeS004G009082P07AtanP6) / (13 : Rat))) + (q11EdgeS004G009082P07AtanUp - q11EdgeS004G009082P07AtanDown)) = q11EdgeS004G009082P07AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_802d99f89beea4ee : q11EdgeS004G009082P07AtanShifted.lo = N3.frac (1233049658866759525002569547108609776105748689986168403827568570545115771909354418418442374613798281777923916991493966755521110689601540355496361460831986545187021433) (((43392181396484375 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G009082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b111a3122ae56fdf : q11EdgeS004G009082P07AtanShifted.hi = N3.frac (246609931773757981121881110941494852094189460943703127602450418544071935566947456674609617529132387254481188692366856196408107111850071796205345689735784820600486171) (((8678436279296875 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G009082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G009082P07AtanShifted_exact : atanS q11EdgeS004G009082P07AtanReduced = q11EdgeS004G009082P07AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G009082P07AtanReduced q11EdgeS004G009082P07AtanRatio q11EdgeS004G009082P07AtanIndex q11EdgeS004G009082P07AtanSeries q11EdgeS004G009082P07AtanShifted
    q11EdgeS004G009082P07AtanIndex_exact q11EdgeS004G009082P07AtanRatio_exact q11EdgeS004G009082P07AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G009082P07AtanSeries.lo = N3.frac (2139566282397503741608381279397529469983219429654781258512177039460236530066106346643538202470214230559980468461919662218719871900765128950021342664393) (((455 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_656aed5d39560cb9
  have hBridge9 : q11EdgeS004G009082P07AtanSeries.hi = N3.frac (2139566282418793825337046253084387091953319435569754880113773939398434655324516202099886152742394381148417074030925840655343611401964552961031489677623) (((455 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_9f037af5313bc56c
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((455 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt12 : (((43392181396484375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt13 : ((463647609000806116214 : Int) * ((455 * 2 ^ 494 : Nat) : Int) + (2139566282397503741608381279397529469983219429654781258512177039460236530066106346643538202470214230559980468461919662218719871900765128950021342664393 : Int) * 1000000000000000000000) * (((43392181396484375 * 2 ^ 494 : Nat) : Int) : Int) = (1233049658866759525002569547108609776105748689986168403827568570545115771909354418418442374613798281777923916991493966755521110689601540355496361460831986545187021433 : Int) * 1000000000000000000000 * ((455 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS004G009082P07AtanSeries.lo) = N3.frac (1233049658866759525002569547108609776105748689986168403827568570545115771909354418418442374613798281777923916991493966755521110689601540355496361460831986545187021433) (((43392181396484375 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((455 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt17 : (((8678436279296875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt18 : ((463647609000806116215 : Int) * ((455 * 2 ^ 494 : Nat) : Int) + (2139566282418793825337046253084387091953319435569754880113773939398434655324516202099886152742394381148417074030925840655343611401964552961031489677623 : Int) * 1000000000000000000000) * (((8678436279296875 * 2 ^ 494 : Nat) : Int) : Int) = (246609931773757981121881110941494852094189460943703127602450418544071935566947456674609617529132387254481188692366856196408107111850071796205345689735784820600486171 : Int) * 1000000000000000000000 * ((455 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS004G009082P07AtanSeries.hi) = N3.frac (246609931773757981121881110941494852094189460943703127602450418544071935566947456674609617529132387254481188692366856196408107111850071796205345689735784820600486171) (((8678436279296875 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G009082P07AtanShifted.lo = N3.frac (1233049658866759525002569547108609776105748689986168403827568570545115771909354418418442374613798281777923916991493966755521110689601540355496361460831986545187021433) (((43392181396484375 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_802d99f89beea4ee
  have hBridge21 : q11EdgeS004G009082P07AtanShifted.hi = N3.frac (246609931773757981121881110941494852094189460943703127602450418544071935566947456674609617529132387254481188692366856196408107111850071796205345689735784820600486171) (((8678436279296875 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_b111a3122ae56fdf
  have hInt22 : (((43392181396484375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt23 : (((43392181396484375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt24 : (1233049658866759525002569547108609776105748689986168403827568570545115771909354418418442374613798281777923916991493966755521110689601540355496361460831986545187021433 : Int) * ((43392181396484375 * 2 ^ 494 : Nat) : Int) = (1233049658866759525002569547108609776105748689986168403827568570545115771909354418418442374613798281777923916991493966755521110689601540355496361460831986545187021433 : Int) * ((43392181396484375 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS004G009082P07AtanSeries.lo) = q11EdgeS004G009082P07AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((8678436279296875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt27 : (((8678436279296875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt28 : (246609931773757981121881110941494852094189460943703127602450418544071935566947456674609617529132387254481188692366856196408107111850071796205345689735784820600486171 : Int) * ((8678436279296875 * 2 ^ 494 : Nat) : Int) = (246609931773757981121881110941494852094189460943703127602450418544071935566947456674609617529132387254481188692366856196408107111850071796205345689735784820600486171 : Int) * ((8678436279296875 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS004G009082P07AtanSeries.hi) = q11EdgeS004G009082P07AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G009082P07AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_596c5391c6a27256 : q11EdgeS004G009082P07AtanPositive.lo = N3.frac (450625123221933461908789584527902588516604428646639909370899025246594361486641956365261497977763698902690128911421528520820004948154102774853132689110852832484378341) (((8678436279296875 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G009082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2273ce9087533204 : q11EdgeS004G009082P07AtanPositive.hi = N3.frac (2253125616111697690161880770788328805583210029368327176891644368368470102996412306285831516523518034610704071628181463446851646904639957604619693159448671796912004487) (((43392181396484375 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G009082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G009082P07AtanPositive_exact : atanP q11EdgeS004G009082P07AtanMagnitude = q11EdgeS004G009082P07AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G009082P07AtanMagnitude q11EdgeS004G009082P07AtanReduced q11EdgeS004G009082P07AtanShifted q11EdgeS004G009082P07AtanPositive
    q11EdgeS004G009082P07AtanReduced_exact q11EdgeS004G009082P07AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G009082P07AtanMagnitude = N3.frac (11290329024420297443) (7009232178906250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (7009232178906250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7009232178906249999 rfl
  have hInt7 : (1 : Int) * 7009232178906250000 < (11290329024420297443 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4281096845514047442 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G009082P07AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G009082P07AtanShifted.lo = N3.frac (1233049658866759525002569547108609776105748689986168403827568570545115771909354418418442374613798281777923916991493966755521110689601540355496361460831986545187021433) (((43392181396484375 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_802d99f89beea4ee
  have hBridge24 : q11EdgeS004G009082P07AtanShifted.hi = N3.frac (246609931773757981121881110941494852094189460943703127602450418544071935566947456674609617529132387254481188692366856196408107111850071796205345689735784820600486171) (((8678436279296875 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_b111a3122ae56fdf
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((8678436279296875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt32 : (((8678436279296875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt33 : ((157079632679489661923 : Int) * ((8678436279296875 * 2 ^ 494 : Nat) : Int) - (246609931773757981121881110941494852094189460943703127602450418544071935566947456674609617529132387254481188692366856196408107111850071796205345689735784820600486171 : Int) * 100000000000000000000) * (((8678436279296875 * 2 ^ 494 : Nat) : Int) : Int) = (450625123221933461908789584527902588516604428646639909370899025246594361486641956365261497977763698902690128911421528520820004948154102774853132689110852832484378341 : Int) * 100000000000000000000 * ((8678436279296875 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G009082P07AtanShifted.hi) = N3.frac (450625123221933461908789584527902588516604428646639909370899025246594361486641956365261497977763698902690128911421528520820004948154102774853132689110852832484378341) (((8678436279296875 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((43392181396484375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt42 : (((43392181396484375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt43 : ((314159265358979323847 : Int) * ((43392181396484375 * 2 ^ 494 : Nat) : Int) - (1233049658866759525002569547108609776105748689986168403827568570545115771909354418418442374613798281777923916991493966755521110689601540355496361460831986545187021433 : Int) * 200000000000000000000) * (((43392181396484375 * 2 ^ 494 : Nat) : Int) : Int) = (2253125616111697690161880770788328805583210029368327176891644368368470102996412306285831516523518034610704071628181463446851646904639957604619693159448671796912004487 : Int) * 200000000000000000000 * ((43392181396484375 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G009082P07AtanShifted.lo) = N3.frac (2253125616111697690161880770788328805583210029368327176891644368368470102996412306285831516523518034610704071628181463446851646904639957604619693159448671796912004487) (((43392181396484375 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G009082P07AtanPositive.lo = N3.frac (450625123221933461908789584527902588516604428646639909370899025246594361486641956365261497977763698902690128911421528520820004948154102774853132689110852832484378341) (((8678436279296875 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_596c5391c6a27256
  have hBridge46 : q11EdgeS004G009082P07AtanPositive.hi = N3.frac (2253125616111697690161880770788328805583210029368327176891644368368470102996412306285831516523518034610704071628181463446851646904639957604619693159448671796912004487) (((43392181396484375 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_2273ce9087533204
  have hInt47 : (((8678436279296875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt48 : (((8678436279296875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt49 : (450625123221933461908789584527902588516604428646639909370899025246594361486641956365261497977763698902690128911421528520820004948154102774853132689110852832484378341 : Int) * ((8678436279296875 * 2 ^ 494 : Nat) : Int) = (450625123221933461908789584527902588516604428646639909370899025246594361486641956365261497977763698902690128911421528520820004948154102774853132689110852832484378341 : Int) * ((8678436279296875 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G009082P07AtanShifted.hi) = q11EdgeS004G009082P07AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((43392181396484375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt52 : (((43392181396484375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt53 : (2253125616111697690161880770788328805583210029368327176891644368368470102996412306285831516523518034610704071628181463446851646904639957604619693159448671796912004487 : Int) * ((43392181396484375 * 2 ^ 494 : Nat) : Int) = (2253125616111697690161880770788328805583210029368327176891644368368470102996412306285831516523518034610704071628181463446851646904639957604619693159448671796912004487 : Int) * ((43392181396484375 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G009082P07AtanShifted.lo) = q11EdgeS004G009082P07AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G009082P07AtanValue_exact : atanI q11EdgeS004G009082P07AtanArgument = q11EdgeS004G009082P07AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G009082P07AtanArgument q11EdgeS004G009082P07AtanMagnitude q11EdgeS004G009082P07AtanPositive q11EdgeS004G009082P07AtanValue
    q11EdgeS004G009082P07AtanMagnitude_exact q11EdgeS004G009082P07AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G009082P07AtanArgument = N3.frac (11290329024420297443) (7009232178906250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (7009232178906250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7009232178906249999 rfl
  have hInt7 : (0 : Int) * 7009232178906250000 ≤ (11290329024420297443 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11290329024420297443 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G009082P07AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G009082P07AtanPositive.lo = N3.frac (450625123221933461908789584527902588516604428646639909370899025246594361486641956365261497977763698902690128911421528520820004948154102774853132689110852832484378341) (((8678436279296875 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_596c5391c6a27256
  have hBridge10 : q11EdgeS004G009082P07AtanPositive.hi = N3.frac (2253125616111697690161880770788328805583210029368327176891644368368470102996412306285831516523518034610704071628181463446851646904639957604619693159448671796912004487) (((43392181396484375 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_2273ce9087533204
  have hInt11 : 0 < ((8678436279296875 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 8678436279296875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt12 : (1116235654013 : Int) * ((8678436279296875 * 2 ^ 494 : Nat) : Int) ≤ (450625123221933461908789584527902588516604428646639909370899025246594361486641956365261497977763698902690128911421528520820004948154102774853132689110852832484378341 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 390409370166345345311595151371437405658812136291990300556063214459096830642431065759623021067194721428025782155699384940163567630175910242446600752479079804348399616 rfl
  have hInt13 : (450625123221933461908789584527902588516604428646639909370899025246594361486641956365261497977763698902690128911421528520820004948154102774853132689110852832484378341 : Int) * 1099511627776 < ((1116235654013 : Int)+1) * ((8678436279296875 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 53464251831709800087975704739778428439816662118185284956723165737635713471004358351233002962145543221262109613125619252782941411722892824541533647520920195651600383 rfl
  have hBridge14 : (rdn q11EdgeS004G009082P07AtanPositive.lo) = N3.frac (1116235654013) 1099511627776 := root129_rdn_cert (1116235654013 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((43392181396484375 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 43392181396484375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt16 : ((1116235654015 : Int)-1) * ((43392181396484375 * 2 ^ 494 : Nat) : Int) < (2253125616111697690161880770788328805583210029368327176891644368368470102996412306285831516523518034610704071628181463446851646904639957604619693159448671796912004487 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1965105839069637603924479290527901536071638685068148146262881478882187788688695359544305642198969229604570251008004119996696783650582367362404034143900943736385830911 rfl
  have hInt17 : (2253125616111697690161880770788328805583210029368327176891644368368470102996412306285831516523518034610704071628181463446851646904639957604619693159448671796912004487 : Int) * 1099511627776 ≤ (1116235654015 : Int) * ((43392181396484375 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 254262270920638123073374990028177634421505306982729781301050422101474931878481761009974477947732093641869207836120900968035761558911647972536637856099056263614169088 rfl
  have hBridge18 : (rup q11EdgeS004G009082P07AtanPositive.hi) = N3.frac (1116235654015) 1099511627776 := root129_rup_cert (1116235654015 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G009082P07AtanValue.lo = N3.frac (1116235654013) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G009082P07AtanValue.hi = N3.frac (1116235654015) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1116235654013 : Int) * 1099511627776 = (1116235654013 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G009082P07AtanPositive.lo) = q11EdgeS004G009082P07AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1116235654015 : Int) * 1099511627776 = (1116235654015 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G009082P07AtanPositive.hi) = q11EdgeS004G009082P07AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G009082P07 : EV := ⟨⟨((-89916718563 : Rat) / 549755813888), ((-89916718557 : Rat) / 549755813888)⟩, ⟨((471409985271 : Rat) / 2199023255552), ((471409985289 : Rat) / 2199023255552)⟩, ⟨((1116235654013 : Rat) / 1099511627776), ((1116235654015 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G009082P07AtU_exact : edge q11EdgeS004G009082P07U q11EdgeS004G009082Y = q11EdgeS004G009082P07 := by
  refine q11Edge082_exact q11EdgeS004G009082P07U q11EdgeS004G009082Y q11EdgeS004G009082P07LogArgument q11EdgeS004G009082P07AtanArgument q11EdgeS004G009082P07LogValue q11EdgeS004G009082P07AtanValue q11EdgeS004G009082P07
    q11EdgeS004G009082P07LogArgument_exact q11EdgeS004G009082P07AtanArgument_exact q11EdgeS004G009082P07LogValue_exact q11EdgeS004G009082P07AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G009082P07U = N3.frac (11290329024420297443) (10724959104908800625) := rfl
  have hBridge5 : q11EdgeS004G009082Y = N3.frac (11214771486250000) (17159934567854081) := rfl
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
  have hInt17 : 0 < (10724959104908800625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10724959104908800624 rfl
  have hInt18 : (0 : Int) * 10724959104908800625 ≤ (11290329024420297443 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11290329024420297443 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G009082P07U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (17159934567854081 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17159934567854080 rfl
  have hInt22 : (0 : Int) * 17159934567854081 ≤ (11214771486250000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11214771486250000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G009082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G009082P07LogValue.lo = N3.frac (471409985271) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G009082P07LogValue.hi = N3.frac (471409985289) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (471409985271 : Int) * (2199023255552 : Int) = (471409985271 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G009082P07LogValue.lo) = N3.frac (471409985271) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (471409985289 : Int) * (2199023255552 : Int) = (471409985289 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G009082P07LogValue.hi) = N3.frac (471409985289) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G009082P07AtanValue.lo = N3.frac (1116235654013) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G009082P07AtanValue.hi = N3.frac (1116235654015) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((471409985271 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1727613270281 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G009082P07LogValue.lo) - (1 : Rat)) = N3.frac (-1727613270281) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (10724959104908800625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (23584434486538614654443192320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (11290329024420297443 : Int) * (-1727613270281 : Int) * (23584434486538614654443192320000 : Int) = (-19505322248427242375735972191483 : Int) * 10724959104908800625 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G009082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G009082P07LogValue.lo) - (1 : Rat))) = N3.frac (-19505322248427242375735972191483) (23584434486538614654443192320000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (17159934567854081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1179221724326930732722159616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (11214771486250000 : Int) * (1116235654013 : Int) * (1179221724326930732722159616 : Int) = (782395486535038299176328125 : Int) * 17159934567854081 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G009082Y * q11EdgeS004G009082P07AtanValue.lo) = N3.frac (782395486535038299176328125) (1179221724326930732722159616) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (23584434486538614654443192320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1179221724326930732722159616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (23584434486538614654443192320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-19505322248427242375735972191483 : Int) * 1179221724326930732722159616 + (782395486535038299176328125 : Int) * 23584434486538614654443192320000) * (23584434486538614654443192320000 : Int) = (-3857412517726476392209409691483 : Int) * 23584434486538614654443192320000 * 1179221724326930732722159616 := rfl
  have hBridge57 : ((q11EdgeS004G009082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G009082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS004G009082Y * q11EdgeS004G009082P07AtanValue.lo)) = N3.frac (-3857412517726476392209409691483) (23584434486538614654443192320000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((471409985289 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1727613270263 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G009082P07LogValue.hi) - (1 : Rat)) = N3.frac (-1727613270263) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (10724959104908800625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (23584434486538614654443192320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (11290329024420297443 : Int) * (-1727613270263 : Int) * (23584434486538614654443192320000 : Int) = (-19505322248224016453296406837509 : Int) * 10724959104908800625 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS004G009082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G009082P07LogValue.hi) - (1 : Rat))) = N3.frac (-19505322248224016453296406837509) (23584434486538614654443192320000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (17159934567854081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1179221724326930732722159616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (11214771486250000 : Int) * (1116235654015 : Int) * (1179221724326930732722159616 : Int) = (782395486536440145612109375 : Int) * 17159934567854081 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G009082Y * q11EdgeS004G009082P07AtanValue.hi) = N3.frac (782395486536440145612109375) (1179221724326930732722159616) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (23584434486538614654443192320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1179221724326930732722159616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (23584434486538614654443192320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-19505322248224016453296406837509 : Int) * 1179221724326930732722159616 + (782395486536440145612109375 : Int) * 23584434486538614654443192320000) * (23584434486538614654443192320000 : Int) = (-3857412517495213541054219337509 : Int) * 23584434486538614654443192320000 * 1179221724326930732722159616 := rfl
  have hBridge77 : ((q11EdgeS004G009082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G009082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS004G009082Y * q11EdgeS004G009082P07AtanValue.hi)) = N3.frac (-3857412517495213541054219337509) (23584434486538614654443192320000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (23584434486538614654443192320000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-179833437126 : Int) * 23584434486538614654443192320000 ≤ (-3857412517726476392209409691483 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18251539099948187670902778888192 rfl
  have hInt80 : (-3857412517726476392209409691483 : Int) * 1099511627776 < ((-179833437126 : Int)+1) * 23584434486538614654443192320000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5332895386590426983540413431807 rfl
  have hBridge81 : (rdn ((q11EdgeS004G009082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G009082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS004G009082Y * q11EdgeS004G009082P07AtanValue.lo))) = N3.frac (-179833437126) 1099511627776 := root129_rdn_cert (-179833437126 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (23584434486538614654443192320000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-179833437114 : Int)-1) * 23584434486538614654443192320000 < (-3857412517495213541054219337509 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13098953665785574561114033750015 rfl
  have hInt84 : (-3857412517495213541054219337509 : Int) * 1099511627776 ≤ (-179833437114 : Int) * 23584434486538614654443192320000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10485480820753040093329158569984 rfl
  have hBridge85 : (rup ((q11EdgeS004G009082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G009082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS004G009082Y * q11EdgeS004G009082P07AtanValue.hi))) = N3.frac (-179833437114) 1099511627776 := root129_rup_cert (-179833437114 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G009082P07.g.lo = N3.frac (-89916718563) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-179833437126 : Int) * 549755813888 = (-89916718563 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G009082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G009082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS004G009082Y * q11EdgeS004G009082P07AtanValue.lo))) = q11EdgeS004G009082P07.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G009082P07.g.hi = N3.frac (-89916718557) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-179833437114 : Int) * 549755813888 = (-89916718557 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G009082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G009082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS004G009082Y * q11EdgeS004G009082P07AtanValue.hi))) = q11EdgeS004G009082P07.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G009082P07.l.lo = N3.frac (471409985271) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (471409985271 : Int) * 2199023255552 = (471409985271 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G009082P07LogValue.lo) = q11EdgeS004G009082P07.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G009082P07.l.hi = N3.frac (471409985289) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (471409985289 : Int) * 2199023255552 = (471409985289 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G009082P07LogValue.hi) = q11EdgeS004G009082P07.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G009082P07.a.lo = N3.frac (1116235654013) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1116235654013 : Int) * 1099511627776 = (1116235654013 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G009082P07AtanValue.lo = q11EdgeS004G009082P07.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G009082P07.a.hi = N3.frac (1116235654015) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1116235654015 : Int) * 1099511627776 = (1116235654015 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G009082P07AtanValue.hi = q11EdgeS004G009082P07.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G009082P07_exact : edge (q11EdgeS004G009082X - pinnedEdge 7) q11EdgeS004G009082Y = q11EdgeS004G009082P07 := by
  rw [q11EdgeS004G009082P07U_exact]
  exact q11EdgeS004G009082P07AtU_exact

end Li2Lean.P0.Q11Data
end
