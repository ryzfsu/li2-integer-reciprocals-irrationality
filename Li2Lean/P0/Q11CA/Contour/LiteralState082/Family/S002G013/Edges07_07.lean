/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G013.Coordinates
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
def q11EdgeS002G013082P07U : Rat := ((12449407216033961603 : Rat) / 9816020748875500625)
def q11EdgeS002G013082P07LogArgument : Rat := ((157568602791165943326076446948978329609 : Rat) / 96354263342354344104540436344375390625)
def q11EdgeS002G013082P07AtanArgument : Rat := ((12449407216033961603 : Rat) / 1606506383593750000)
theorem q11EdgeS002G013082P07U_exact : q11EdgeS002G013082X - pinnedEdge 7 = q11EdgeS002G013082P07U := by
  have hBridge1 : q11EdgeS002G013082X = N3.frac (187939444468151198449) (78528165991004005000) := rfl
  have hBridge2 : pinnedEdge 7 = N3.frac (36) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (78528165991004005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (9816020748875500625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((187939444468151198449 : Int) * 32 - (36 : Int) * 78528165991004005000) * (9816020748875500625 : Int) = (12449407216033961603 : Int) * 78528165991004005000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G013082X - pinnedEdge 7) = N3.frac (12449407216033961603) (9816020748875500625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G013082P07U = N3.frac (12449407216033961603) (9816020748875500625) := rfl
  have hInt9 : (9816020748875500625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (9816020748875500625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (12449407216033961603 : Int) * 9816020748875500625 = (12449407216033961603 : Int) * 9816020748875500625 := rfl
  have hBridge12 : (q11EdgeS002G013082X - pinnedEdge 7) = q11EdgeS002G013082P07U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G013082P07LogArgument_exact : q11EdgeS002G013082P07U ^ 2 + q11EdgeS002G013082Y ^ 2 = q11EdgeS002G013082P07LogArgument := by
  have hBridge1 : q11EdgeS002G013082P07U = N3.frac (12449407216033961603) (9816020748875500625) := rfl
  have hInt2 : (9816020748875500625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (9816020748875500625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (96354263342354344104540436344375390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12449407216033961603 : Int) * (12449407216033961603 : Int) * (96354263342354344104540436344375390625 : Int) = (154987740030638474306911407886478329609 : Int) * 9816020748875500625 * 9816020748875500625 := rfl
  have hBridge6 : (q11EdgeS002G013082P07U * q11EdgeS002G013082P07U) = N3.frac (154987740030638474306911407886478329609) (96354263342354344104540436344375390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G013082P07U ^ 2) = (q11EdgeS002G013082P07U * q11EdgeS002G013082P07U) := pow_two q11EdgeS002G013082P07U
  have hBridge8 : (q11EdgeS002G013082P07U ^ 2) = N3.frac (154987740030638474306911407886478329609) (96354263342354344104540436344375390625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G013082Y = N3.frac (2570410213750000) (15705633198200801) := rfl
  have hInt10 : (15705633198200801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (15705633198200801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (246666914156427120907623517041601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2570410213750000 : Int) * (2570410213750000 : Int) * (246666914156427120907623517041601 : Int) = (6607008666950320689062500000000 : Int) * 15705633198200801 * 15705633198200801 := rfl
  have hBridge14 : (q11EdgeS002G013082Y * q11EdgeS002G013082Y) = N3.frac (6607008666950320689062500000000) (246666914156427120907623517041601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G013082Y ^ 2) = (q11EdgeS002G013082Y * q11EdgeS002G013082Y) := pow_two q11EdgeS002G013082Y
  have hBridge16 : (q11EdgeS002G013082Y ^ 2) = N3.frac (6607008666950320689062500000000) (246666914156427120907623517041601) := hBridge15.trans hBridge14
  have hInt17 : (96354263342354344104540436344375390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (246666914156427120907623517041601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (96354263342354344104540436344375390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((154987740030638474306911407886478329609 : Int) * 246666914156427120907623517041601 + (6607008666950320689062500000000 : Int) * 96354263342354344104540436344375390625) * (96354263342354344104540436344375390625 : Int) = (157568602791165943326076446948978329609 : Int) * 96354263342354344104540436344375390625 * 246666914156427120907623517041601 := rfl
  have hBridge21 : ((q11EdgeS002G013082P07U ^ 2) + (q11EdgeS002G013082Y ^ 2)) = N3.frac (157568602791165943326076446948978329609) (96354263342354344104540436344375390625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G013082P07LogArgument = N3.frac (157568602791165943326076446948978329609) (96354263342354344104540436344375390625) := rfl
  have hInt23 : (96354263342354344104540436344375390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (96354263342354344104540436344375390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (157568602791165943326076446948978329609 : Int) * 96354263342354344104540436344375390625 = (157568602791165943326076446948978329609 : Int) * 96354263342354344104540436344375390625 := rfl
  have hBridge26 : ((q11EdgeS002G013082P07U ^ 2) + (q11EdgeS002G013082Y ^ 2)) = q11EdgeS002G013082P07LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G013082P07AtanArgument_exact : q11EdgeS002G013082P07U / q11EdgeS002G013082Y = q11EdgeS002G013082P07AtanArgument := by
  have hBridge1 : q11EdgeS002G013082P07U = N3.frac (12449407216033961603) (9816020748875500625) := rfl
  have hBridge2 : q11EdgeS002G013082Y = N3.frac (2570410213750000) (15705633198200801) := rfl
  have hInt3 : (9816020748875500625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (15705633198200801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1606506383593750000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (2570410213750000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (12449407216033961603 : Int) * 15705633198200801 * (1606506383593750000 : Int) = (12449407216033961603 : Int) * 9816020748875500625 * (2570410213750000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G013082P07U / q11EdgeS002G013082Y) = N3.frac (12449407216033961603) (1606506383593750000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G013082P07AtanArgument = N3.frac (12449407216033961603) (1606506383593750000) := rfl
  have hInt10 : (1606506383593750000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1606506383593750000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12449407216033961603 : Int) * 1606506383593750000 = (12449407216033961603 : Int) * 1606506383593750000 := rfl
  have hBridge13 : (q11EdgeS002G013082P07U / q11EdgeS002G013082Y) = q11EdgeS002G013082P07AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G013082P07LogK : Int := 1
def q11EdgeS002G013082P07LogDown : Rat := ((899018398001 : Rat) / 1099511627776)
def q11EdgeS002G013082P07LogUp : Rat := ((449509199001 : Rat) / 549755813888)
def q11EdgeS002G013082P07LogY : Rat := ((-200493229775 : Rat) / 1998530025777)
theorem q11EdgeS002G013082P07LogK_exact : logRed q11EdgeS002G013082P07LogArgument = q11EdgeS002G013082P07LogK := by
  have hBridge1 : q11EdgeS002G013082P07LogArgument = N3.frac (157568602791165943326076446948978329609) (96354263342354344104540436344375390625) := rfl
  have hInt2 : (96354263342354344104540436344375390625 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-18738482508641203640411355860136350836 : Int) * 157568602791165943326076446948978329609 + (30643133006190778149821882655081462261 : Int) * 96354263342354344104540436344375390625 = 1 := rfl
  have hBridge4 : q11EdgeS002G013082P07LogArgument.num = (157568602791165943326076446948978329609 : Int) ∧ q11EdgeS002G013082P07LogArgument.den = (96354263342354344104540436344375390625 : Nat) := N3.canonical hInt2 (-18738482508641203640411355860136350836) (30643133006190778149821882655081462261) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 126 ≤ 157568602791165943326076446948978329609 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (157568602791165943326076446948978329609 : Nat) < 2 ^ (126 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 157568602791165943326076446948978329609 = 126 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 126 ≤ 96354263342354344104540436344375390625 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (96354263342354344104540436344375390625 : Nat) < 2 ^ (126 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 96354263342354344104540436344375390625 = 126 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (96354263342354344104540436344375390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (96354263342354344104540436344375390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (157568602791165943326076446948978329609 : Int) * 1 * (96354263342354344104540436344375390625 : Int) = (157568602791165943326076446948978329609 : Int) * 96354263342354344104540436344375390625 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS002G013082P07LogArgument / pow2z (0 : Int)) = N3.frac (157568602791165943326076446948978329609) (96354263342354344104540436344375390625) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (96354263342354344104540436344375390625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 96354263342354344104540436344375390624 rfl
  have hInt41 : (4 : Int) * 96354263342354344104540436344375390625 < (157568602791165943326076446948978329609 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 87288755004080453560067595469433426326 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS002G013082P07LogArgument / pow2z (0 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (126 : Int) - 126 = 0 := rfl
  have he : (Nat.log2 q11EdgeS002G013082P07LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G013082P07LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 157568602791165943326076446948978329609 : Int) - (Nat.log2 96354263342354344104540436344375390625 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS002G013082P07LogArgument (0) he hBridge42
theorem q11EdgeS002G013082P07LogDown_exact : rdn (q11EdgeS002G013082P07LogArgument / pow2z q11EdgeS002G013082P07LogK) = q11EdgeS002G013082P07LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G013082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS002G013082P07LogK]
  have hBridge8 : pow2z q11EdgeS002G013082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G013082P07LogArgument = N3.frac (157568602791165943326076446948978329609) (96354263342354344104540436344375390625) := rfl
  have hInt10 : (96354263342354344104540436344375390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (192708526684708688209080872688750781250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (157568602791165943326076446948978329609 : Int) * 1 * (192708526684708688209080872688750781250 : Int) = (157568602791165943326076446948978329609 : Int) * 96354263342354344104540436344375390625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS002G013082P07LogArgument / pow2z q11EdgeS002G013082P07LogK) = N3.frac (157568602791165943326076446948978329609) (192708526684708688209080872688750781250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (192708526684708688209080872688750781250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (899018398001 : Int) * 192708526684708688209080872688750781250 ≤ (157568602791165943326076446948978329609 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 85078842294793826993911155228859338334 rfl
  have hInt18 : (157568602791165943326076446948978329609 : Int) * 1099511627776 < ((899018398001 : Int)+1) * 192708526684708688209080872688750781250 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 107629684389914861215169717459891442915 rfl
  have hBridge19 : (rdn (q11EdgeS002G013082P07LogArgument / pow2z q11EdgeS002G013082P07LogK)) = N3.frac (899018398001) 1099511627776 := root129_rdn_cert (899018398001 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G013082P07LogDown = N3.frac (899018398001) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (899018398001 : Int) * 1099511627776 = (899018398001 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G013082P07LogArgument / pow2z q11EdgeS002G013082P07LogK)) = q11EdgeS002G013082P07LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G013082P07LogUp_exact : rup (q11EdgeS002G013082P07LogArgument / pow2z q11EdgeS002G013082P07LogK) = q11EdgeS002G013082P07LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G013082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS002G013082P07LogK]
  have hBridge8 : pow2z q11EdgeS002G013082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G013082P07LogArgument = N3.frac (157568602791165943326076446948978329609) (96354263342354344104540436344375390625) := rfl
  have hInt10 : (96354263342354344104540436344375390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (192708526684708688209080872688750781250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (157568602791165943326076446948978329609 : Int) * 1 * (192708526684708688209080872688750781250 : Int) = (157568602791165943326076446948978329609 : Int) * 96354263342354344104540436344375390625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS002G013082P07LogArgument / pow2z q11EdgeS002G013082P07LogK) = N3.frac (157568602791165943326076446948978329609) (192708526684708688209080872688750781250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (192708526684708688209080872688750781250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((899018398002 : Int)-1) * 192708526684708688209080872688750781250 < (157568602791165943326076446948978329609 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 85078842294793826993911155228859338333 rfl
  have hInt18 : (157568602791165943326076446948978329609 : Int) * 1099511627776 ≤ (899018398002 : Int) * 192708526684708688209080872688750781250 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 107629684389914861215169717459891442916 rfl
  have hBridge19 : (rup (q11EdgeS002G013082P07LogArgument / pow2z q11EdgeS002G013082P07LogK)) = N3.frac (899018398002) 1099511627776 := root129_rup_cert (899018398002 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G013082P07LogUp = N3.frac (449509199001) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (899018398002 : Int) * 549755813888 = (449509199001 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G013082P07LogArgument / pow2z q11EdgeS002G013082P07LogK)) = q11EdgeS002G013082P07LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G013082P07LogY_exact : logCoordinate q11EdgeS002G013082P07LogDown = q11EdgeS002G013082P07LogY := by
  have hBridge1 : q11EdgeS002G013082P07LogDown = N3.frac (899018398001) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((899018398001 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-200493229775 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G013082P07LogDown - (1 : Rat)) = N3.frac (-200493229775) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((899018398001 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1998530025777 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G013082P07LogDown + (1 : Rat)) = N3.frac (1998530025777) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1998530025777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1998530025777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-200493229775 : Int) * 1099511627776 * (1998530025777 : Int) = (-200493229775 : Int) * 1099511627776 * (1998530025777 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G013082P07LogDown - (1 : Rat)) / (q11EdgeS002G013082P07LogDown + (1 : Rat))) = N3.frac (-200493229775) (1998530025777) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G013082P07LogDown = ((q11EdgeS002G013082P07LogDown - (1 : Rat)) / (q11EdgeS002G013082P07LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G013082P07LogDown = N3.frac (-200493229775) (1998530025777) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G013082P07LogY = N3.frac (-200493229775) (1998530025777) := rfl
  have hInt23 : (1998530025777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1998530025777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-200493229775 : Int) * 1998530025777 = (-200493229775 : Int) * 1998530025777 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G013082P07LogDown = q11EdgeS002G013082P07LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G013082P07LogH0 : Rat := ((78534562967796116790594931818258119401613870822934310736773055801487673877474693541179991358743048317490320095615568493592348 : Rat) / 78270390347925407319364100547106032699844744052189630176585279904545671760513549419598639942495510961688014088412674450092973)
def q11EdgeS002G013082P07LogH1 : Rat := ((6571861151458667858845265100213074983854582765278326487040564284704714300928603215613379850035177679 : Rat) / 19596393193749695305106491597711153334631550926834337963040461516928368012235082031947802131267545037)
def q11EdgeS002G013082P07LogH2 : Rat := ((4941856097890526479689217261190671272728309814316480060439703489113510162528 : Rat) / 24531538970037727263971846495624963020475557087615655501990331724240834703265)
def q11EdgeS002G013082P07LogH3 : Rat := ((176868077700972312414247070175370495493467019167351 : Rat) / 1228381974761403985692753182486439073125599534418957)
def q11EdgeS002G013082P07LogH4 : Rat := ((4921902524436097516438516 : Rat) / 43935344903254379128991019)
def q11EdgeS002G013082P07LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G013082P07LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G013082P07LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G013082P07LogP1 : Rat := ((40197535185610946550625 : Rat) / 3994122263932216284453729)
def q11EdgeS002G013082P07LogP2 : Rat := ((1615841834998430075155178898168970585687890625 : Rat) / 15953012659239012801204586785538169780851942005441)
def q11EdgeS002G013082P07LogP3 : Rat := ((64952859016731550361260359350823043252860161534602243395176025390625 : Rat) / 63718283039059031854472328560064839014222226201599105199974887595430739489)
def q11EdgeS002G013082P07LogP4 : Rat := ((2610944835731093724515866825805273529038556497702057369212567687091771288117724761962890625 : Rat) / 254498612905840198767616773996248744605604557491355038481044954765303480678377688726594832873604481)
def q11EdgeS002G013082P07LogP5 : Rat := ((104953546901989832931021322782133301477384093638489549610710978034751826978913065547445982554988517856597900390625 : Rat) / 1016498575947083211939793513598779645452529143534930262033575063695398334552124018436345973279162480021922260888476291559649)
def q11EdgeS002G013082P07LogP6 : Rat := ((4218873894447405063212631143898072986209428654709069369188034788487472401312041975470354922649003794132079044720243387281894683837890625 : Rat) / 4060019593445637892344173263127071891177781760999442384080091724226479540663180199385051147956584587959621394138199037746273735816191014417383981121)
theorem q11EdgeS002G013082P07LogH6_exact : hsum (q11EdgeS002G013082P07LogY ^ 2) 6 0 = q11EdgeS002G013082P07LogH6 := by
  have hBridge1 : q11EdgeS002G013082P07LogY = N3.frac (-200493229775) (1998530025777) := rfl
  have hInt2 : (1998530025777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1998530025777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3994122263932216284453729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-200493229775 : Int) * (-200493229775 : Int) * (3994122263932216284453729 : Int) = (40197535185610946550625 : Int) * 1998530025777 * 1998530025777 := rfl
  have hBridge6 : (q11EdgeS002G013082P07LogY * q11EdgeS002G013082P07LogY) = N3.frac (40197535185610946550625) (3994122263932216284453729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G013082P07LogY ^ 2) = (q11EdgeS002G013082P07LogY * q11EdgeS002G013082P07LogY) := pow_two q11EdgeS002G013082P07LogY
  have hBridge8 : (q11EdgeS002G013082P07LogY ^ 2) = N3.frac (40197535185610946550625) (3994122263932216284453729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G013082P07LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G013082P07LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G013082P07LogH5_exact : hsum (q11EdgeS002G013082P07LogY ^ 2) 5 1 = q11EdgeS002G013082P07LogH5 := by
  have hBridge1 : q11EdgeS002G013082P07LogY = N3.frac (-200493229775) (1998530025777) := rfl
  have hInt2 : (1998530025777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1998530025777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3994122263932216284453729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-200493229775 : Int) * (-200493229775 : Int) * (3994122263932216284453729 : Int) = (40197535185610946550625 : Int) * 1998530025777 * 1998530025777 := rfl
  have hBridge6 : (q11EdgeS002G013082P07LogY * q11EdgeS002G013082P07LogY) = N3.frac (40197535185610946550625) (3994122263932216284453729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G013082P07LogY ^ 2) = (q11EdgeS002G013082P07LogY * q11EdgeS002G013082P07LogY) := pow_two q11EdgeS002G013082P07LogY
  have hBridge8 : (q11EdgeS002G013082P07LogY ^ 2) = N3.frac (40197535185610946550625) (3994122263932216284453729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G013082P07LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G013082P07LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3994122263932216284453729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (40197535185610946550625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3994122263932216284453729 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G013082P07LogY ^ 2) * q11EdgeS002G013082P07LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G013082P07LogY ^ 2) * q11EdgeS002G013082P07LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G013082P07LogY ^ 2) * q11EdgeS002G013082P07LogH6)) = q11EdgeS002G013082P07LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G013082P07LogY ^ 2) 5 0 q11EdgeS002G013082P07LogH6 q11EdgeS002G013082P07LogH5 q11EdgeS002G013082P07LogH6_exact hBridge32
theorem q11EdgeS002G013082P07LogH4_exact : hsum (q11EdgeS002G013082P07LogY ^ 2) 4 2 = q11EdgeS002G013082P07LogH4 := by
  have hBridge1 : q11EdgeS002G013082P07LogY = N3.frac (-200493229775) (1998530025777) := rfl
  have hInt2 : (1998530025777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1998530025777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3994122263932216284453729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-200493229775 : Int) * (-200493229775 : Int) * (3994122263932216284453729 : Int) = (40197535185610946550625 : Int) * 1998530025777 * 1998530025777 := rfl
  have hBridge6 : (q11EdgeS002G013082P07LogY * q11EdgeS002G013082P07LogY) = N3.frac (40197535185610946550625) (3994122263932216284453729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G013082P07LogY ^ 2) = (q11EdgeS002G013082P07LogY * q11EdgeS002G013082P07LogY) := pow_two q11EdgeS002G013082P07LogY
  have hBridge8 : (q11EdgeS002G013082P07LogY ^ 2) = N3.frac (40197535185610946550625) (3994122263932216284453729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G013082P07LogH4 = N3.frac (4921902524436097516438516) (43935344903254379128991019) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G013082P07LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3994122263932216284453729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (43935344903254379128991019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (40197535185610946550625 : Int) * (1 : Int) * (43935344903254379128991019 : Int) = (40197535185610946550625 : Int) * 3994122263932216284453729 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G013082P07LogY ^ 2) * q11EdgeS002G013082P07LogH5) = N3.frac (40197535185610946550625) (43935344903254379128991019) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (43935344903254379128991019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (43935344903254379128991019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 43935344903254379128991019 + (40197535185610946550625 : Int) * 9) * (43935344903254379128991019 : Int) = (4921902524436097516438516 : Int) * 9 * 43935344903254379128991019 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G013082P07LogY ^ 2) * q11EdgeS002G013082P07LogH5)) = N3.frac (4921902524436097516438516) (43935344903254379128991019) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (43935344903254379128991019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (43935344903254379128991019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4921902524436097516438516 : Int) * 43935344903254379128991019 = (4921902524436097516438516 : Int) * 43935344903254379128991019 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G013082P07LogY ^ 2) * q11EdgeS002G013082P07LogH5)) = q11EdgeS002G013082P07LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G013082P07LogY ^ 2) 4 1 q11EdgeS002G013082P07LogH5 q11EdgeS002G013082P07LogH4 q11EdgeS002G013082P07LogH5_exact hBridge32
theorem q11EdgeS002G013082P07LogH3_exact : hsum (q11EdgeS002G013082P07LogY ^ 2) 3 3 = q11EdgeS002G013082P07LogH3 := by
  have hBridge1 : q11EdgeS002G013082P07LogY = N3.frac (-200493229775) (1998530025777) := rfl
  have hInt2 : (1998530025777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1998530025777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3994122263932216284453729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-200493229775 : Int) * (-200493229775 : Int) * (3994122263932216284453729 : Int) = (40197535185610946550625 : Int) * 1998530025777 * 1998530025777 := rfl
  have hBridge6 : (q11EdgeS002G013082P07LogY * q11EdgeS002G013082P07LogY) = N3.frac (40197535185610946550625) (3994122263932216284453729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G013082P07LogY ^ 2) = (q11EdgeS002G013082P07LogY * q11EdgeS002G013082P07LogY) := pow_two q11EdgeS002G013082P07LogY
  have hBridge8 : (q11EdgeS002G013082P07LogY ^ 2) = N3.frac (40197535185610946550625) (3994122263932216284453729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G013082P07LogH3 = N3.frac (176868077700972312414247070175370495493467019167351) (1228381974761403985692753182486439073125599534418957) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G013082P07LogH4 = N3.frac (4921902524436097516438516) (43935344903254379128991019) := rfl
  have hInt19 : (3994122263932216284453729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (43935344903254379128991019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (175483139251629140813250454640919867589371362059851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (40197535185610946550625 : Int) * (4921902524436097516438516 : Int) * (175483139251629140813250454640919867589371362059851 : Int) = (197848349906167371570945076350089700585093872500 : Int) * 3994122263932216284453729 * 43935344903254379128991019 := rfl
  have hBridge23 : ((q11EdgeS002G013082P07LogY ^ 2) * q11EdgeS002G013082P07LogH4) = N3.frac (197848349906167371570945076350089700585093872500) (175483139251629140813250454640919867589371362059851) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (175483139251629140813250454640919867589371362059851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1228381974761403985692753182486439073125599534418957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 175483139251629140813250454640919867589371362059851 + (197848349906167371570945076350089700585093872500 : Int) * 7) * (1228381974761403985692753182486439073125599534418957 : Int) = (176868077700972312414247070175370495493467019167351 : Int) * 7 * 175483139251629140813250454640919867589371362059851 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G013082P07LogY ^ 2) * q11EdgeS002G013082P07LogH4)) = N3.frac (176868077700972312414247070175370495493467019167351) (1228381974761403985692753182486439073125599534418957) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1228381974761403985692753182486439073125599534418957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1228381974761403985692753182486439073125599534418957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (176868077700972312414247070175370495493467019167351 : Int) * 1228381974761403985692753182486439073125599534418957 = (176868077700972312414247070175370495493467019167351 : Int) * 1228381974761403985692753182486439073125599534418957 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G013082P07LogY ^ 2) * q11EdgeS002G013082P07LogH4)) = q11EdgeS002G013082P07LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G013082P07LogY ^ 2) 3 2 q11EdgeS002G013082P07LogH4 q11EdgeS002G013082P07LogH3 q11EdgeS002G013082P07LogH4_exact hBridge32
theorem q11EdgeS002G013082P07LogH2_exact : hsum (q11EdgeS002G013082P07LogY ^ 2) 2 4 = q11EdgeS002G013082P07LogH2 := by
  have hBridge1 : q11EdgeS002G013082P07LogY = N3.frac (-200493229775) (1998530025777) := rfl
  have hInt2 : (1998530025777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1998530025777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3994122263932216284453729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-200493229775 : Int) * (-200493229775 : Int) * (3994122263932216284453729 : Int) = (40197535185610946550625 : Int) * 1998530025777 * 1998530025777 := rfl
  have hBridge6 : (q11EdgeS002G013082P07LogY * q11EdgeS002G013082P07LogY) = N3.frac (40197535185610946550625) (3994122263932216284453729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G013082P07LogY ^ 2) = (q11EdgeS002G013082P07LogY * q11EdgeS002G013082P07LogY) := pow_two q11EdgeS002G013082P07LogY
  have hBridge8 : (q11EdgeS002G013082P07LogY ^ 2) = N3.frac (40197535185610946550625) (3994122263932216284453729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G013082P07LogH2 = N3.frac (4941856097890526479689217261190671272728309814316480060439703489113510162528) (24531538970037727263971846495624963020475557087615655501990331724240834703265) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G013082P07LogH3 = N3.frac (176868077700972312414247070175370495493467019167351) (1228381974761403985692753182486439073125599534418957) := rfl
  have hInt19 : (3994122263932216284453729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1228381974761403985692753182486439073125599534418957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4906307794007545452794369299124992604095111417523131100398066344848166940653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (40197535185610946550625 : Int) * (176868077700972312414247070175370495493467019167351 : Int) * (4906307794007545452794369299124992604095111417523131100398066344848166940653 : Int) = (7109660776596205378969592413135733726639679358669792008327428853068644375 : Int) * 3994122263932216284453729 * 1228381974761403985692753182486439073125599534418957 := rfl
  have hBridge23 : ((q11EdgeS002G013082P07LogY ^ 2) * q11EdgeS002G013082P07LogH3) = N3.frac (7109660776596205378969592413135733726639679358669792008327428853068644375) (4906307794007545452794369299124992604095111417523131100398066344848166940653) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4906307794007545452794369299124992604095111417523131100398066344848166940653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (24531538970037727263971846495624963020475557087615655501990331724240834703265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4906307794007545452794369299124992604095111417523131100398066344848166940653 + (7109660776596205378969592413135733726639679358669792008327428853068644375 : Int) * 5) * (24531538970037727263971846495624963020475557087615655501990331724240834703265 : Int) = (4941856097890526479689217261190671272728309814316480060439703489113510162528 : Int) * 5 * 4906307794007545452794369299124992604095111417523131100398066344848166940653 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G013082P07LogY ^ 2) * q11EdgeS002G013082P07LogH3)) = N3.frac (4941856097890526479689217261190671272728309814316480060439703489113510162528) (24531538970037727263971846495624963020475557087615655501990331724240834703265) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (24531538970037727263971846495624963020475557087615655501990331724240834703265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (24531538970037727263971846495624963020475557087615655501990331724240834703265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4941856097890526479689217261190671272728309814316480060439703489113510162528 : Int) * 24531538970037727263971846495624963020475557087615655501990331724240834703265 = (4941856097890526479689217261190671272728309814316480060439703489113510162528 : Int) * 24531538970037727263971846495624963020475557087615655501990331724240834703265 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G013082P07LogY ^ 2) * q11EdgeS002G013082P07LogH3)) = q11EdgeS002G013082P07LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G013082P07LogY ^ 2) 2 3 q11EdgeS002G013082P07LogH3 q11EdgeS002G013082P07LogH2 q11EdgeS002G013082P07LogH3_exact hBridge32
theorem q11EdgeS002G013082P07LogH1_exact : hsum (q11EdgeS002G013082P07LogY ^ 2) 1 5 = q11EdgeS002G013082P07LogH1 := by
  have hBridge1 : q11EdgeS002G013082P07LogY = N3.frac (-200493229775) (1998530025777) := rfl
  have hInt2 : (1998530025777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1998530025777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3994122263932216284453729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-200493229775 : Int) * (-200493229775 : Int) * (3994122263932216284453729 : Int) = (40197535185610946550625 : Int) * 1998530025777 * 1998530025777 := rfl
  have hBridge6 : (q11EdgeS002G013082P07LogY * q11EdgeS002G013082P07LogY) = N3.frac (40197535185610946550625) (3994122263932216284453729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G013082P07LogY ^ 2) = (q11EdgeS002G013082P07LogY * q11EdgeS002G013082P07LogY) := pow_two q11EdgeS002G013082P07LogY
  have hBridge8 : (q11EdgeS002G013082P07LogY ^ 2) = N3.frac (40197535185610946550625) (3994122263932216284453729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G013082P07LogH1 = N3.frac (6571861151458667858845265100213074983854582765278326487040564284704714300928603215613379850035177679) (19596393193749695305106491597711153334631550926834337963040461516928368012235082031947802131267545037) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G013082P07LogH2 = N3.frac (4941856097890526479689217261190671272728309814316480060439703489113510162528) (24531538970037727263971846495624963020475557087615655501990331724240834703265) := rfl
  have hInt19 : (3994122263932216284453729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (24531538970037727263971846495624963020475557087615655501990331724240834703265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (19596393193749695305106491597711153334631550926834337963040461516928368012235082031947802131267545037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (40197535185610946550625 : Int) * (4941856097890526479689217261190671272728309814316480060439703489113510162528 : Int) * (19596393193749695305106491597711153334631550926834337963040461516928368012235082031947802131267545037 : Int) = (39730086875436090476434567642690538977399123000213832693743779061924963516909204964112472945996000 : Int) * 3994122263932216284453729 * 24531538970037727263971846495624963020475557087615655501990331724240834703265 := rfl
  have hBridge23 : ((q11EdgeS002G013082P07LogY ^ 2) * q11EdgeS002G013082P07LogH2) = N3.frac (39730086875436090476434567642690538977399123000213832693743779061924963516909204964112472945996000) (19596393193749695305106491597711153334631550926834337963040461516928368012235082031947802131267545037) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (19596393193749695305106491597711153334631550926834337963040461516928368012235082031947802131267545037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (19596393193749695305106491597711153334631550926834337963040461516928368012235082031947802131267545037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 19596393193749695305106491597711153334631550926834337963040461516928368012235082031947802131267545037 + (39730086875436090476434567642690538977399123000213832693743779061924963516909204964112472945996000 : Int) * 3) * (19596393193749695305106491597711153334631550926834337963040461516928368012235082031947802131267545037 : Int) = (6571861151458667858845265100213074983854582765278326487040564284704714300928603215613379850035177679 : Int) * 3 * 19596393193749695305106491597711153334631550926834337963040461516928368012235082031947802131267545037 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G013082P07LogY ^ 2) * q11EdgeS002G013082P07LogH2)) = N3.frac (6571861151458667858845265100213074983854582765278326487040564284704714300928603215613379850035177679) (19596393193749695305106491597711153334631550926834337963040461516928368012235082031947802131267545037) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (19596393193749695305106491597711153334631550926834337963040461516928368012235082031947802131267545037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (19596393193749695305106491597711153334631550926834337963040461516928368012235082031947802131267545037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6571861151458667858845265100213074983854582765278326487040564284704714300928603215613379850035177679 : Int) * 19596393193749695305106491597711153334631550926834337963040461516928368012235082031947802131267545037 = (6571861151458667858845265100213074983854582765278326487040564284704714300928603215613379850035177679 : Int) * 19596393193749695305106491597711153334631550926834337963040461516928368012235082031947802131267545037 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G013082P07LogY ^ 2) * q11EdgeS002G013082P07LogH2)) = q11EdgeS002G013082P07LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G013082P07LogY ^ 2) 1 4 q11EdgeS002G013082P07LogH2 q11EdgeS002G013082P07LogH1 q11EdgeS002G013082P07LogH2_exact hBridge32
theorem q11EdgeS002G013082P07LogH0_exact : hsum (q11EdgeS002G013082P07LogY ^ 2) 0 6 = q11EdgeS002G013082P07LogH0 := by
  have hBridge1 : q11EdgeS002G013082P07LogY = N3.frac (-200493229775) (1998530025777) := rfl
  have hInt2 : (1998530025777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1998530025777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3994122263932216284453729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-200493229775 : Int) * (-200493229775 : Int) * (3994122263932216284453729 : Int) = (40197535185610946550625 : Int) * 1998530025777 * 1998530025777 := rfl
  have hBridge6 : (q11EdgeS002G013082P07LogY * q11EdgeS002G013082P07LogY) = N3.frac (40197535185610946550625) (3994122263932216284453729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G013082P07LogY ^ 2) = (q11EdgeS002G013082P07LogY * q11EdgeS002G013082P07LogY) := pow_two q11EdgeS002G013082P07LogY
  have hBridge8 : (q11EdgeS002G013082P07LogY ^ 2) = N3.frac (40197535185610946550625) (3994122263932216284453729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G013082P07LogH0 = N3.frac (78534562967796116790594931818258119401613870822934310736773055801487673877474693541179991358743048317490320095615568493592348) (78270390347925407319364100547106032699844744052189630176585279904545671760513549419598639942495510961688014088412674450092973) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G013082P07LogH1 = N3.frac (6571861151458667858845265100213074983854582765278326487040564284704714300928603215613379850035177679) (19596393193749695305106491597711153334631550926834337963040461516928368012235082031947802131267545037) := rfl
  have hInt19 : (3994122263932216284453729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (19596393193749695305106491597711153334631550926834337963040461516928368012235082031947802131267545037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (78270390347925407319364100547106032699844744052189630176585279904545671760513549419598639942495510961688014088412674450092973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (40197535185610946550625 : Int) * (6571861151458667858845265100213074983854582765278326487040564284704714300928603215613379850035177679 : Int) * (78270390347925407319364100547106032699844744052189630176585279904545671760513549419598639942495510961688014088412674450092973 : Int) = (264172619870709471230831271152086701769126770744680560187775896942002116961144121581351416247537355802306007202894043499375 : Int) * 3994122263932216284453729 * 19596393193749695305106491597711153334631550926834337963040461516928368012235082031947802131267545037 := rfl
  have hBridge23 : ((q11EdgeS002G013082P07LogY ^ 2) * q11EdgeS002G013082P07LogH1) = N3.frac (264172619870709471230831271152086701769126770744680560187775896942002116961144121581351416247537355802306007202894043499375) (78270390347925407319364100547106032699844744052189630176585279904545671760513549419598639942495510961688014088412674450092973) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (78270390347925407319364100547106032699844744052189630176585279904545671760513549419598639942495510961688014088412674450092973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (78270390347925407319364100547106032699844744052189630176585279904545671760513549419598639942495510961688014088412674450092973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 78270390347925407319364100547106032699844744052189630176585279904545671760513549419598639942495510961688014088412674450092973 + (264172619870709471230831271152086701769126770744680560187775896942002116961144121581351416247537355802306007202894043499375 : Int) * 1) * (78270390347925407319364100547106032699844744052189630176585279904545671760513549419598639942495510961688014088412674450092973 : Int) = (78534562967796116790594931818258119401613870822934310736773055801487673877474693541179991358743048317490320095615568493592348 : Int) * 1 * 78270390347925407319364100547106032699844744052189630176585279904545671760513549419598639942495510961688014088412674450092973 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G013082P07LogY ^ 2) * q11EdgeS002G013082P07LogH1)) = N3.frac (78534562967796116790594931818258119401613870822934310736773055801487673877474693541179991358743048317490320095615568493592348) (78270390347925407319364100547106032699844744052189630176585279904545671760513549419598639942495510961688014088412674450092973) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (78270390347925407319364100547106032699844744052189630176585279904545671760513549419598639942495510961688014088412674450092973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (78270390347925407319364100547106032699844744052189630176585279904545671760513549419598639942495510961688014088412674450092973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (78534562967796116790594931818258119401613870822934310736773055801487673877474693541179991358743048317490320095615568493592348 : Int) * 78270390347925407319364100547106032699844744052189630176585279904545671760513549419598639942495510961688014088412674450092973 = (78534562967796116790594931818258119401613870822934310736773055801487673877474693541179991358743048317490320095615568493592348 : Int) * 78270390347925407319364100547106032699844744052189630176585279904545671760513549419598639942495510961688014088412674450092973 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G013082P07LogY ^ 2) * q11EdgeS002G013082P07LogH1)) = q11EdgeS002G013082P07LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G013082P07LogY ^ 2) 0 5 q11EdgeS002G013082P07LogH1 q11EdgeS002G013082P07LogH0 q11EdgeS002G013082P07LogH1_exact hBridge32
theorem q11EdgeS002G013082P07LogP0_exact : (q11EdgeS002G013082P07LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G013082P07LogP0 := by
  have hBridge1 : q11EdgeS002G013082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G013082P07LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G013082P07LogP1_exact : (q11EdgeS002G013082P07LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G013082P07LogP1 := by
  have hBridge1 : q11EdgeS002G013082P07LogP1 = N3.frac (40197535185610946550625) (3994122263932216284453729) := rfl
  have hBridge2 : q11EdgeS002G013082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G013082P07LogY = N3.frac (-200493229775) (1998530025777) := rfl
  have hInt4 : (1998530025777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1998530025777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3994122263932216284453729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-200493229775 : Int) * (-200493229775 : Int) * (3994122263932216284453729 : Int) = (40197535185610946550625 : Int) * 1998530025777 * 1998530025777 := rfl
  have hBridge8 : (q11EdgeS002G013082P07LogY * q11EdgeS002G013082P07LogY) = N3.frac (40197535185610946550625) (3994122263932216284453729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G013082P07LogY ^ 2) = (q11EdgeS002G013082P07LogY * q11EdgeS002G013082P07LogY) := pow_two q11EdgeS002G013082P07LogY
  have hBridge10 : (q11EdgeS002G013082P07LogY ^ 2) = N3.frac (40197535185610946550625) (3994122263932216284453729) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3994122263932216284453729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3994122263932216284453729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (40197535185610946550625 : Int) * (3994122263932216284453729 : Int) = (40197535185610946550625 : Int) * 1 * 3994122263932216284453729 := rfl
  have hBridge15 : (q11EdgeS002G013082P07LogP0 * (q11EdgeS002G013082P07LogY ^ 2)) = N3.frac (40197535185610946550625) (3994122263932216284453729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3994122263932216284453729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3994122263932216284453729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (40197535185610946550625 : Int) * 3994122263932216284453729 = (40197535185610946550625 : Int) * 3994122263932216284453729 := rfl
  have hBridge19 : (q11EdgeS002G013082P07LogP0 * (q11EdgeS002G013082P07LogY ^ 2)) = q11EdgeS002G013082P07LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G013082P07LogY ^ 2) 0 q11EdgeS002G013082P07LogP0 q11EdgeS002G013082P07LogP1 q11EdgeS002G013082P07LogP0_exact hBridge19
theorem q11EdgeS002G013082P07LogP2_exact : (q11EdgeS002G013082P07LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G013082P07LogP2 := by
  have hBridge1 : q11EdgeS002G013082P07LogP2 = N3.frac (1615841834998430075155178898168970585687890625) (15953012659239012801204586785538169780851942005441) := rfl
  have hBridge2 : q11EdgeS002G013082P07LogP1 = N3.frac (40197535185610946550625) (3994122263932216284453729) := rfl
  have hBridge3 : q11EdgeS002G013082P07LogY = N3.frac (-200493229775) (1998530025777) := rfl
  have hInt4 : (1998530025777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1998530025777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3994122263932216284453729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-200493229775 : Int) * (-200493229775 : Int) * (3994122263932216284453729 : Int) = (40197535185610946550625 : Int) * 1998530025777 * 1998530025777 := rfl
  have hBridge8 : (q11EdgeS002G013082P07LogY * q11EdgeS002G013082P07LogY) = N3.frac (40197535185610946550625) (3994122263932216284453729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G013082P07LogY ^ 2) = (q11EdgeS002G013082P07LogY * q11EdgeS002G013082P07LogY) := pow_two q11EdgeS002G013082P07LogY
  have hBridge10 : (q11EdgeS002G013082P07LogY ^ 2) = N3.frac (40197535185610946550625) (3994122263932216284453729) := hBridge9.trans hBridge8
  have hInt11 : (3994122263932216284453729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3994122263932216284453729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (15953012659239012801204586785538169780851942005441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (40197535185610946550625 : Int) * (40197535185610946550625 : Int) * (15953012659239012801204586785538169780851942005441 : Int) = (1615841834998430075155178898168970585687890625 : Int) * 3994122263932216284453729 * 3994122263932216284453729 := rfl
  have hBridge15 : (q11EdgeS002G013082P07LogP1 * (q11EdgeS002G013082P07LogY ^ 2)) = N3.frac (1615841834998430075155178898168970585687890625) (15953012659239012801204586785538169780851942005441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (15953012659239012801204586785538169780851942005441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (15953012659239012801204586785538169780851942005441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1615841834998430075155178898168970585687890625 : Int) * 15953012659239012801204586785538169780851942005441 = (1615841834998430075155178898168970585687890625 : Int) * 15953012659239012801204586785538169780851942005441 := rfl
  have hBridge19 : (q11EdgeS002G013082P07LogP1 * (q11EdgeS002G013082P07LogY ^ 2)) = q11EdgeS002G013082P07LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G013082P07LogY ^ 2) 1 q11EdgeS002G013082P07LogP1 q11EdgeS002G013082P07LogP2 q11EdgeS002G013082P07LogP1_exact hBridge19
theorem q11EdgeS002G013082P07LogP3_exact : (q11EdgeS002G013082P07LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G013082P07LogP3 := by
  have hBridge1 : q11EdgeS002G013082P07LogP3 = N3.frac (64952859016731550361260359350823043252860161534602243395176025390625) (63718283039059031854472328560064839014222226201599105199974887595430739489) := rfl
  have hBridge2 : q11EdgeS002G013082P07LogP2 = N3.frac (1615841834998430075155178898168970585687890625) (15953012659239012801204586785538169780851942005441) := rfl
  have hBridge3 : q11EdgeS002G013082P07LogY = N3.frac (-200493229775) (1998530025777) := rfl
  have hInt4 : (1998530025777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1998530025777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3994122263932216284453729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-200493229775 : Int) * (-200493229775 : Int) * (3994122263932216284453729 : Int) = (40197535185610946550625 : Int) * 1998530025777 * 1998530025777 := rfl
  have hBridge8 : (q11EdgeS002G013082P07LogY * q11EdgeS002G013082P07LogY) = N3.frac (40197535185610946550625) (3994122263932216284453729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G013082P07LogY ^ 2) = (q11EdgeS002G013082P07LogY * q11EdgeS002G013082P07LogY) := pow_two q11EdgeS002G013082P07LogY
  have hBridge10 : (q11EdgeS002G013082P07LogY ^ 2) = N3.frac (40197535185610946550625) (3994122263932216284453729) := hBridge9.trans hBridge8
  have hInt11 : (15953012659239012801204586785538169780851942005441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3994122263932216284453729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (63718283039059031854472328560064839014222226201599105199974887595430739489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1615841834998430075155178898168970585687890625 : Int) * (40197535185610946550625 : Int) * (63718283039059031854472328560064839014222226201599105199974887595430739489 : Int) = (64952859016731550361260359350823043252860161534602243395176025390625 : Int) * 15953012659239012801204586785538169780851942005441 * 3994122263932216284453729 := rfl
  have hBridge15 : (q11EdgeS002G013082P07LogP2 * (q11EdgeS002G013082P07LogY ^ 2)) = N3.frac (64952859016731550361260359350823043252860161534602243395176025390625) (63718283039059031854472328560064839014222226201599105199974887595430739489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (63718283039059031854472328560064839014222226201599105199974887595430739489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (63718283039059031854472328560064839014222226201599105199974887595430739489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (64952859016731550361260359350823043252860161534602243395176025390625 : Int) * 63718283039059031854472328560064839014222226201599105199974887595430739489 = (64952859016731550361260359350823043252860161534602243395176025390625 : Int) * 63718283039059031854472328560064839014222226201599105199974887595430739489 := rfl
  have hBridge19 : (q11EdgeS002G013082P07LogP2 * (q11EdgeS002G013082P07LogY ^ 2)) = q11EdgeS002G013082P07LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G013082P07LogY ^ 2) 2 q11EdgeS002G013082P07LogP2 q11EdgeS002G013082P07LogP3 q11EdgeS002G013082P07LogP2_exact hBridge19
theorem q11EdgeS002G013082P07LogP4_exact : (q11EdgeS002G013082P07LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G013082P07LogP4 := by
  have hBridge1 : q11EdgeS002G013082P07LogP4 = N3.frac (2610944835731093724515866825805273529038556497702057369212567687091771288117724761962890625) (254498612905840198767616773996248744605604557491355038481044954765303480678377688726594832873604481) := rfl
  have hBridge2 : q11EdgeS002G013082P07LogP3 = N3.frac (64952859016731550361260359350823043252860161534602243395176025390625) (63718283039059031854472328560064839014222226201599105199974887595430739489) := rfl
  have hBridge3 : q11EdgeS002G013082P07LogY = N3.frac (-200493229775) (1998530025777) := rfl
  have hInt4 : (1998530025777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1998530025777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3994122263932216284453729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-200493229775 : Int) * (-200493229775 : Int) * (3994122263932216284453729 : Int) = (40197535185610946550625 : Int) * 1998530025777 * 1998530025777 := rfl
  have hBridge8 : (q11EdgeS002G013082P07LogY * q11EdgeS002G013082P07LogY) = N3.frac (40197535185610946550625) (3994122263932216284453729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G013082P07LogY ^ 2) = (q11EdgeS002G013082P07LogY * q11EdgeS002G013082P07LogY) := pow_two q11EdgeS002G013082P07LogY
  have hBridge10 : (q11EdgeS002G013082P07LogY ^ 2) = N3.frac (40197535185610946550625) (3994122263932216284453729) := hBridge9.trans hBridge8
  have hInt11 : (63718283039059031854472328560064839014222226201599105199974887595430739489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3994122263932216284453729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (254498612905840198767616773996248744605604557491355038481044954765303480678377688726594832873604481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (64952859016731550361260359350823043252860161534602243395176025390625 : Int) * (40197535185610946550625 : Int) * (254498612905840198767616773996248744605604557491355038481044954765303480678377688726594832873604481 : Int) = (2610944835731093724515866825805273529038556497702057369212567687091771288117724761962890625 : Int) * 63718283039059031854472328560064839014222226201599105199974887595430739489 * 3994122263932216284453729 := rfl
  have hBridge15 : (q11EdgeS002G013082P07LogP3 * (q11EdgeS002G013082P07LogY ^ 2)) = N3.frac (2610944835731093724515866825805273529038556497702057369212567687091771288117724761962890625) (254498612905840198767616773996248744605604557491355038481044954765303480678377688726594832873604481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (254498612905840198767616773996248744605604557491355038481044954765303480678377688726594832873604481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (254498612905840198767616773996248744605604557491355038481044954765303480678377688726594832873604481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2610944835731093724515866825805273529038556497702057369212567687091771288117724761962890625 : Int) * 254498612905840198767616773996248744605604557491355038481044954765303480678377688726594832873604481 = (2610944835731093724515866825805273529038556497702057369212567687091771288117724761962890625 : Int) * 254498612905840198767616773996248744605604557491355038481044954765303480678377688726594832873604481 := rfl
  have hBridge19 : (q11EdgeS002G013082P07LogP3 * (q11EdgeS002G013082P07LogY ^ 2)) = q11EdgeS002G013082P07LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G013082P07LogY ^ 2) 3 q11EdgeS002G013082P07LogP3 q11EdgeS002G013082P07LogP4 q11EdgeS002G013082P07LogP3_exact hBridge19
theorem q11EdgeS002G013082P07LogP5_exact : (q11EdgeS002G013082P07LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G013082P07LogP5 := by
  have hBridge1 : q11EdgeS002G013082P07LogP5 = N3.frac (104953546901989832931021322782133301477384093638489549610710978034751826978913065547445982554988517856597900390625) (1016498575947083211939793513598779645452529143534930262033575063695398334552124018436345973279162480021922260888476291559649) := rfl
  have hBridge2 : q11EdgeS002G013082P07LogP4 = N3.frac (2610944835731093724515866825805273529038556497702057369212567687091771288117724761962890625) (254498612905840198767616773996248744605604557491355038481044954765303480678377688726594832873604481) := rfl
  have hBridge3 : q11EdgeS002G013082P07LogY = N3.frac (-200493229775) (1998530025777) := rfl
  have hInt4 : (1998530025777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1998530025777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3994122263932216284453729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-200493229775 : Int) * (-200493229775 : Int) * (3994122263932216284453729 : Int) = (40197535185610946550625 : Int) * 1998530025777 * 1998530025777 := rfl
  have hBridge8 : (q11EdgeS002G013082P07LogY * q11EdgeS002G013082P07LogY) = N3.frac (40197535185610946550625) (3994122263932216284453729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G013082P07LogY ^ 2) = (q11EdgeS002G013082P07LogY * q11EdgeS002G013082P07LogY) := pow_two q11EdgeS002G013082P07LogY
  have hBridge10 : (q11EdgeS002G013082P07LogY ^ 2) = N3.frac (40197535185610946550625) (3994122263932216284453729) := hBridge9.trans hBridge8
  have hInt11 : (254498612905840198767616773996248744605604557491355038481044954765303480678377688726594832873604481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3994122263932216284453729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1016498575947083211939793513598779645452529143534930262033575063695398334552124018436345973279162480021922260888476291559649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2610944835731093724515866825805273529038556497702057369212567687091771288117724761962890625 : Int) * (40197535185610946550625 : Int) * (1016498575947083211939793513598779645452529143534930262033575063695398334552124018436345973279162480021922260888476291559649 : Int) = (104953546901989832931021322782133301477384093638489549610710978034751826978913065547445982554988517856597900390625 : Int) * 254498612905840198767616773996248744605604557491355038481044954765303480678377688726594832873604481 * 3994122263932216284453729 := rfl
  have hBridge15 : (q11EdgeS002G013082P07LogP4 * (q11EdgeS002G013082P07LogY ^ 2)) = N3.frac (104953546901989832931021322782133301477384093638489549610710978034751826978913065547445982554988517856597900390625) (1016498575947083211939793513598779645452529143534930262033575063695398334552124018436345973279162480021922260888476291559649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1016498575947083211939793513598779645452529143534930262033575063695398334552124018436345973279162480021922260888476291559649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1016498575947083211939793513598779645452529143534930262033575063695398334552124018436345973279162480021922260888476291559649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (104953546901989832931021322782133301477384093638489549610710978034751826978913065547445982554988517856597900390625 : Int) * 1016498575947083211939793513598779645452529143534930262033575063695398334552124018436345973279162480021922260888476291559649 = (104953546901989832931021322782133301477384093638489549610710978034751826978913065547445982554988517856597900390625 : Int) * 1016498575947083211939793513598779645452529143534930262033575063695398334552124018436345973279162480021922260888476291559649 := rfl
  have hBridge19 : (q11EdgeS002G013082P07LogP4 * (q11EdgeS002G013082P07LogY ^ 2)) = q11EdgeS002G013082P07LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G013082P07LogY ^ 2) 4 q11EdgeS002G013082P07LogP4 q11EdgeS002G013082P07LogP5 q11EdgeS002G013082P07LogP4_exact hBridge19
theorem q11EdgeS002G013082P07LogP6_exact : (q11EdgeS002G013082P07LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G013082P07LogP6 := by
  have hBridge1 : q11EdgeS002G013082P07LogP6 = N3.frac (4218873894447405063212631143898072986209428654709069369188034788487472401312041975470354922649003794132079044720243387281894683837890625) (4060019593445637892344173263127071891177781760999442384080091724226479540663180199385051147956584587959621394138199037746273735816191014417383981121) := rfl
  have hBridge2 : q11EdgeS002G013082P07LogP5 = N3.frac (104953546901989832931021322782133301477384093638489549610710978034751826978913065547445982554988517856597900390625) (1016498575947083211939793513598779645452529143534930262033575063695398334552124018436345973279162480021922260888476291559649) := rfl
  have hBridge3 : q11EdgeS002G013082P07LogY = N3.frac (-200493229775) (1998530025777) := rfl
  have hInt4 : (1998530025777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1998530025777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3994122263932216284453729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-200493229775 : Int) * (-200493229775 : Int) * (3994122263932216284453729 : Int) = (40197535185610946550625 : Int) * 1998530025777 * 1998530025777 := rfl
  have hBridge8 : (q11EdgeS002G013082P07LogY * q11EdgeS002G013082P07LogY) = N3.frac (40197535185610946550625) (3994122263932216284453729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G013082P07LogY ^ 2) = (q11EdgeS002G013082P07LogY * q11EdgeS002G013082P07LogY) := pow_two q11EdgeS002G013082P07LogY
  have hBridge10 : (q11EdgeS002G013082P07LogY ^ 2) = N3.frac (40197535185610946550625) (3994122263932216284453729) := hBridge9.trans hBridge8
  have hInt11 : (1016498575947083211939793513598779645452529143534930262033575063695398334552124018436345973279162480021922260888476291559649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3994122263932216284453729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4060019593445637892344173263127071891177781760999442384080091724226479540663180199385051147956584587959621394138199037746273735816191014417383981121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (104953546901989832931021322782133301477384093638489549610710978034751826978913065547445982554988517856597900390625 : Int) * (40197535185610946550625 : Int) * (4060019593445637892344173263127071891177781760999442384080091724226479540663180199385051147956584587959621394138199037746273735816191014417383981121 : Int) = (4218873894447405063212631143898072986209428654709069369188034788487472401312041975470354922649003794132079044720243387281894683837890625 : Int) * 1016498575947083211939793513598779645452529143534930262033575063695398334552124018436345973279162480021922260888476291559649 * 3994122263932216284453729 := rfl
  have hBridge15 : (q11EdgeS002G013082P07LogP5 * (q11EdgeS002G013082P07LogY ^ 2)) = N3.frac (4218873894447405063212631143898072986209428654709069369188034788487472401312041975470354922649003794132079044720243387281894683837890625) (4060019593445637892344173263127071891177781760999442384080091724226479540663180199385051147956584587959621394138199037746273735816191014417383981121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4060019593445637892344173263127071891177781760999442384080091724226479540663180199385051147956584587959621394138199037746273735816191014417383981121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4060019593445637892344173263127071891177781760999442384080091724226479540663180199385051147956584587959621394138199037746273735816191014417383981121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4218873894447405063212631143898072986209428654709069369188034788487472401312041975470354922649003794132079044720243387281894683837890625 : Int) * 4060019593445637892344173263127071891177781760999442384080091724226479540663180199385051147956584587959621394138199037746273735816191014417383981121 = (4218873894447405063212631143898072986209428654709069369188034788487472401312041975470354922649003794132079044720243387281894683837890625 : Int) * 4060019593445637892344173263127071891177781760999442384080091724226479540663180199385051147956584587959621394138199037746273735816191014417383981121 := rfl
  have hBridge19 : (q11EdgeS002G013082P07LogP5 * (q11EdgeS002G013082P07LogY ^ 2)) = q11EdgeS002G013082P07LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G013082P07LogY ^ 2) 5 q11EdgeS002G013082P07LogP5 q11EdgeS002G013082P07LogP6 q11EdgeS002G013082P07LogP5_exact hBridge19
def q11EdgeS002G013082P07LogPositive : QI := ⟨((540772027999 : Rat) / 1099511627776), ((270386014001 : Rat) / 549755813888)⟩
theorem q11EdgeS002G013082P07LogPositive_exact : logPos q11EdgeS002G013082P07LogArgument q11EdgeS002G013082P07LogK = q11EdgeS002G013082P07LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G013082P07LogArgument q11EdgeS002G013082P07LogK q11EdgeS002G013082P07LogDown q11EdgeS002G013082P07LogUp q11EdgeS002G013082P07LogY q11EdgeS002G013082P07LogH0 q11EdgeS002G013082P07LogP6 q11EdgeS002G013082P07LogPositive
    q11EdgeS002G013082P07LogDown_exact q11EdgeS002G013082P07LogUp_exact q11EdgeS002G013082P07LogY_exact q11EdgeS002G013082P07LogH0_exact q11EdgeS002G013082P07LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G013082P07LogDown = N3.frac (899018398001) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G013082P07LogUp = N3.frac (449509199001) (549755813888) := rfl
  have hBridge6 : q11EdgeS002G013082P07LogY = N3.frac (-200493229775) (1998530025777) := rfl
  have hBridge7 : q11EdgeS002G013082P07LogH0 = N3.frac (78534562967796116790594931818258119401613870822934310736773055801487673877474693541179991358743048317490320095615568493592348) (78270390347925407319364100547106032699844744052189630176585279904545671760513549419598639942495510961688014088412674450092973) := rfl
  have hBridge8 : q11EdgeS002G013082P07LogP6 = N3.frac (4218873894447405063212631143898072986209428654709069369188034788487472401312041975470354922649003794132079044720243387281894683837890625) (4060019593445637892344173263127071891177781760999442384080091724226479540663180199385051147956584587959621394138199037746273735816191014417383981121) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (899018398001 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 899018398000 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G013082P07LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1998530025777 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1998530025776 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-200493229775 : Int) * 1 < (0 : Int) * 1998530025777 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 200493229774 rfl
  have hBridge16 : q11EdgeS002G013082P07LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G013082P07LogY) = N3.frac (200493229775) (1998530025777) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-200493229775) (1998530025777))
  have hInt18 : (1998530025777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (78270390347925407319364100547106032699844744052189630176585279904545671760513549419598639942495510961688014088412674450092973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (156425725239615216288441960337656239334372921234520509030103076509470421483012924892308233273269695319969132855547321425757818629736565021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-200493229775 : Int) * (78534562967796116790594931818258119401613870822934310736773055801487673877474693541179991358743048317490320095615568493592348 : Int) * (156425725239615216288441960337656239334372921234520509030103076509470421483012924892308233273269695319969132855547321425757818629736565021 : Int) = (-15745648178381552769049485223988483673447155308729737102279089818836564985546798928899508432120984441502513898268552144053061242745761700 : Int) * 1998530025777 * 78270390347925407319364100547106032699844744052189630176585279904545671760513549419598639942495510961688014088412674450092973 := rfl
  have hBridge22 : (q11EdgeS002G013082P07LogY * q11EdgeS002G013082P07LogH0) = N3.frac (-15745648178381552769049485223988483673447155308729737102279089818836564985546798928899508432120984441502513898268552144053061242745761700) (156425725239615216288441960337656239334372921234520509030103076509470421483012924892308233273269695319969132855547321425757818629736565021) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (156425725239615216288441960337656239334372921234520509030103076509470421483012924892308233273269695319969132855547321425757818629736565021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (156425725239615216288441960337656239334372921234520509030103076509470421483012924892308233273269695319969132855547321425757818629736565021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-15745648178381552769049485223988483673447155308729737102279089818836564985546798928899508432120984441502513898268552144053061242745761700 : Int) * (156425725239615216288441960337656239334372921234520509030103076509470421483012924892308233273269695319969132855547321425757818629736565021 : Int) = (-31491296356763105538098970447976967346894310617459474204558179637673129971093597857799016864241968883005027796537104288106122485491523400 : Int) * 1 * 156425725239615216288441960337656239334372921234520509030103076509470421483012924892308233273269695319969132855547321425757818629736565021 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G013082P07LogY * q11EdgeS002G013082P07LogH0)) = N3.frac (-31491296356763105538098970447976967346894310617459474204558179637673129971093597857799016864241968883005027796537104288106122485491523400) (156425725239615216288441960337656239334372921234520509030103076509470421483012924892308233273269695319969132855547321425757818629736565021) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1998530025777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (4060019593445637892344173263127071891177781760999442384080091724226479540663180199385051147956584587959621394138199037746273735816191014417383981121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8114071062744035757234808542513101190302064321699896041138212048050870531787548643551802270274136437451823068662175599607417045226430316177530186426659011356017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (200493229775 : Int) * (4218873894447405063212631143898072986209428654709069369188034788487472401312041975470354922649003794132079044720243387281894683837890625 : Int) * (8114071062744035757234808542513101190302064321699896041138212048050870531787548643551802270274136437451823068662175599607417045226430316177530186426659011356017 : Int) = (845855653111192679991188455615877436403807385540054580813030964028912328865226243262422783207469069371769720611558258040233223544061183929443359375 : Int) * 1998530025777 * 4060019593445637892344173263127071891177781760999442384080091724226479540663180199385051147956584587959621394138199037746273735816191014417383981121 := rfl
  have hBridge32 : ((-q11EdgeS002G013082P07LogY) * q11EdgeS002G013082P07LogP6) = N3.frac (845855653111192679991188455615877436403807385540054580813030964028912328865226243262422783207469069371769720611558258040233223544061183929443359375) (8114071062744035757234808542513101190302064321699896041138212048050870531787548643551802270274136437451823068662175599607417045226430316177530186426659011356017) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1998530025777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1998530025777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3994122263932216284453729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-200493229775 : Int) * (-200493229775 : Int) * (3994122263932216284453729 : Int) = (40197535185610946550625 : Int) * 1998530025777 * 1998530025777 := rfl
  have hBridge37 : (q11EdgeS002G013082P07LogY * q11EdgeS002G013082P07LogY) = N3.frac (40197535185610946550625) (3994122263932216284453729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G013082P07LogY ^ 2) = (q11EdgeS002G013082P07LogY * q11EdgeS002G013082P07LogY) := pow_two q11EdgeS002G013082P07LogY
  have hBridge39 : (q11EdgeS002G013082P07LogY ^ 2) = N3.frac (40197535185610946550625) (3994122263932216284453729) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3994122263932216284453729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3994122263932216284453729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3994122263932216284453729 - (40197535185610946550625 : Int) * 1) * (3994122263932216284453729 : Int) = (3953924728746605337903104 : Int) * 1 * 3994122263932216284453729 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G013082P07LogY ^ 2)) = N3.frac (3953924728746605337903104) (3994122263932216284453729) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (8114071062744035757234808542513101190302064321699896041138212048050870531787548643551802270274136437451823068662175599607417045226430316177530186426659011356017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3994122263932216284453729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (8032409652429046887496104805792360955343596261687503620611363817351728390330901197482726501620075473655312925487553744765287522212414615449852917824879583035392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3953924728746605337903104 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (845855653111192679991188455615877436403807385540054580813030964028912328865226243262422783207469069371769720611558258040233223544061183929443359375 : Int) * 3994122263932216284453729 * (8032409652429046887496104805792360955343596261687503620611363817351728390330901197482726501620075473655312925487553744765287522212414615449852917824879583035392 : Int) = (845855653111192679991188455615877436403807385540054580813030964028912328865226243262422783207469069371769720611558258040233223544061183929443359375 : Int) * 8114071062744035757234808542513101190302064321699896041138212048050870531787548643551802270274136437451823068662175599607417045226430316177530186426659011356017 * (3953924728746605337903104 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G013082P07LogY) * q11EdgeS002G013082P07LogP6) / ((1 : Rat) - (q11EdgeS002G013082P07LogY ^ 2))) = N3.frac (845855653111192679991188455615877436403807385540054580813030964028912328865226243262422783207469069371769720611558258040233223544061183929443359375) (8032409652429046887496104805792360955343596261687503620611363817351728390330901197482726501620075473655312925487553744765287522212414615449852917824879583035392) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (8032409652429046887496104805792360955343596261687503620611363817351728390330901197482726501620075473655312925487553744765287522212414615449852917824879583035392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (4016204826214523443748052402896180477671798130843751810305681908675864195165450598741363250810037736827656462743776872382643761106207307724926458912439791517696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (845855653111192679991188455615877436403807385540054580813030964028912328865226243262422783207469069371769720611558258040233223544061183929443359375 : Int) * (4016204826214523443748052402896180477671798130843751810305681908675864195165450598741363250810037736827656462743776872382643761106207307724926458912439791517696 : Int) = (845855653111192679991188455615877436403807385540054580813030964028912328865226243262422783207469069371769720611558258040233223544061183929443359375 : Int) * 1 * 8032409652429046887496104805792360955343596261687503620611363817351728390330901197482726501620075473655312925487553744765287522212414615449852917824879583035392 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G013082P07LogY) * q11EdgeS002G013082P07LogP6) / ((1 : Rat) - (q11EdgeS002G013082P07LogY ^ 2)))) = N3.frac (845855653111192679991188455615877436403807385540054580813030964028912328865226243262422783207469069371769720611558258040233223544061183929443359375) (4016204826214523443748052402896180477671798130843751810305681908675864195165450598741363250810037736827656462743776872382643761106207307724926458912439791517696) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS002G013082P07LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS002G013082P07LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS002G013082P07LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G013082P07LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((449509199001 : Int) * 1099511627776 - (899018398001 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS002G013082P07LogUp - q11EdgeS002G013082P07LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (899018398001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (899018398001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (899018398001 : Int) = (1 : Int) * 1099511627776 * (899018398001 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G013082P07LogUp - q11EdgeS002G013082P07LogDown) / q11EdgeS002G013082P07LogDown) = N3.frac (1) (899018398001) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (156425725239615216288441960337656239334372921234520509030103076509470421483012924892308233273269695319969132855547321425757818629736565021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (4016204826214523443748052402896180477671798130843751810305681908675864195165450598741363250810037736827656462743776872382643761106207307724926458912439791517696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (309247771618518305168600035023005896780728456074968889393537506968041543027739696103084970312372905735729547631270819173463569605177962694819337336257863946862592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-31491296356763105538098970447976967346894310617459474204558179637673129971093597857799016864241968883005027796537104288106122485491523400 : Int) * 4016204826214523443748052402896180477671798130843751810305681908675864195165450598741363250810037736827656462743776872382643761106207307724926458912439791517696 - (845855653111192679991188455615877436403807385540054580813030964028912328865226243262422783207469069371769720611558258040233223544061183929443359375 : Int) * 156425725239615216288441960337656239334372921234520509030103076509470421483012924892308233273269695319969132855547321425757818629736565021) * (309247771618518305168600035023005896780728456074968889393537506968041543027739696103084970312372905735729547631270819173463569605177962694819337336257863946862592 : Int) = (-62257107702711892376595147691366573812021515579903981866717266753857081689425074816249447765828389257249925171671261684038569379254706611562944351081428412988675 : Int) * 156425725239615216288441960337656239334372921234520509030103076509470421483012924892308233273269695319969132855547321425757818629736565021 * 4016204826214523443748052402896180477671798130843751810305681908675864195165450598741363250810037736827656462743776872382643761106207307724926458912439791517696 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G013082P07LogY * q11EdgeS002G013082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS002G013082P07LogY) * q11EdgeS002G013082P07LogP6) / ((1 : Rat) - (q11EdgeS002G013082P07LogY ^ 2))))) = N3.frac (-62257107702711892376595147691366573812021515579903981866717266753857081689425074816249447765828389257249925171671261684038569379254706611562944351081428412988675) (309247771618518305168600035023005896780728456074968889393537506968041543027739696103084970312372905735729547631270819173463569605177962694819337336257863946862592) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G013082P07LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (309247771618518305168600035023005896780728456074968889393537506968041543027739696103084970312372905735729547631270819173463569605177962694819337336257863946862592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (147460828599223282417583482276442478552211978948101467797058824047108432306165550281088338047205403201927923026690873705608162691678029391679447811249668096000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-62257107702711892376595147691366573812021515579903981866717266753857081689425074816249447765828389257249925171671261684038569379254706611562944351081428412988675 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 309247771618518305168600035023005896780728456074968889393537506968041543027739696103084970312372905735729547631270819173463569605177962694819337336257863946862592) * (147460828599223282417583482276442478552211978948101467797058824047108432306165550281088338047205403201927923026690873705608162691678029391679447811249668096000000000000000000000 : Int) = (72525555271677945039200007632942855657856734123475614520883710167591320420511328054828029563499485154953356674814339648704058166654694703409657850034102784284882875879298650657 : Int) * 309247771618518305168600035023005896780728456074968889393537506968041543027739696103084970312372905735729547631270819173463569605177962694819337336257863946862592 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G013082P07LogY * q11EdgeS002G013082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS002G013082P07LogY) * q11EdgeS002G013082P07LogP6) / ((1 : Rat) - (q11EdgeS002G013082P07LogY ^ 2))))) + ((q11EdgeS002G013082P07LogK : Rat) * L2.lo)) = N3.frac (72525555271677945039200007632942855657856734123475614520883710167591320420511328054828029563499485154953356674814339648704058166654694703409657850034102784284882875879298650657) (147460828599223282417583482276442478552211978948101467797058824047108432306165550281088338047205403201927923026690873705608162691678029391679447811249668096000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (156425725239615216288441960337656239334372921234520509030103076509470421483012924892308233273269695319969132855547321425757818629736565021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (4016204826214523443748052402896180477671798130843751810305681908675864195165450598741363250810037736827656462743776872382643761106207307724926458912439791517696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (103082590539506101722866678341001965593576152024989629797845835656013847675913232034361656770790968578576515877090273057821189868392654231606445778752621315620864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-31491296356763105538098970447976967346894310617459474204558179637673129971093597857799016864241968883005027796537104288106122485491523400 : Int) * 4016204826214523443748052402896180477671798130843751810305681908675864195165450598741363250810037736827656462743776872382643761106207307724926458912439791517696 + (845855653111192679991188455615877436403807385540054580813030964028912328865226243262422783207469069371769720611558258040233223544061183929443359375 : Int) * 156425725239615216288441960337656239334372921234520509030103076509470421483012924892308233273269695319969132855547321425757818629736565021) * (103082590539506101722866678341001965593576152024989629797845835656013847675913232034361656770790968578576515877090273057821189868392654231606445778752621315620864 : Int) = (-20752369234193876868672008006215976929952223484899265176448032782803958306988207439201400974788658716211991644996003049021463135838836898379052976252098045214975 : Int) * 156425725239615216288441960337656239334372921234520509030103076509470421483012924892308233273269695319969132855547321425757818629736565021 * 4016204826214523443748052402896180477671798130843751810305681908675864195165450598741363250810037736827656462743776872382643761106207307724926458912439791517696 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G013082P07LogY * q11EdgeS002G013082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS002G013082P07LogY) * q11EdgeS002G013082P07LogP6) / ((1 : Rat) - (q11EdgeS002G013082P07LogY ^ 2))))) = N3.frac (-20752369234193876868672008006215976929952223484899265176448032782803958306988207439201400974788658716211991644996003049021463135838836898379052976252098045214975) (103082590539506101722866678341001965593576152024989629797845835656013847675913232034361656770790968578576515877090273057821189868392654231606445778752621315620864) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (103082590539506101722866678341001965593576152024989629797845835656013847675913232034361656770790968578576515877090273057821189868392654231606445778752621315620864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (899018398001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (103082590539506101722866678341001965593576152024989629797845835656013847675913232034361656770790968578576515877090273057821189868392654231606445778752621315620864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-20752369234193876868672008006215976929952223484899265176448032782803958306988207439201400974788658716211991644996003049021463135838836898379052976252098045214975 : Int) * 899018398001 + (1 : Int) * 103082590539506101722866678341001965593576152024989629797845835656013847675913232034361656770790968578576515877090273057821189868392654231606445778752621315620864) * (103082590539506101722866678341001965593576152024989629797845835656013847675913232034361656770790968578576515877090273057821189868392654231606445778752621315620864 : Int) = (-20752369234079215599482507570148508177321718923366425836864843529252928479896211911598392747467866279499845320108595828738744443537349124848425890622560329466111 : Int) * 103082590539506101722866678341001965593576152024989629797845835656013847675913232034361656770790968578576515877090273057821189868392654231606445778752621315620864 * 899018398001 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G013082P07LogY * q11EdgeS002G013082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS002G013082P07LogY) * q11EdgeS002G013082P07LogP6) / ((1 : Rat) - (q11EdgeS002G013082P07LogY ^ 2))))) + ((q11EdgeS002G013082P07LogUp - q11EdgeS002G013082P07LogDown) / q11EdgeS002G013082P07LogDown)) = N3.frac (-20752369234079215599482507570148508177321718923366425836864843529252928479896211911598392747467866279499845320108595828738744443537349124848425890622560329466111) (103082590539506101722866678341001965593576152024989629797845835656013847675913232034361656770790968578576515877090273057821189868392654231606445778752621315620864) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G013082P07LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (103082590539506101722866678341001965593576152024989629797845835656013847675913232034361656770790968578576515877090273057821189868392654231606445778752621315620864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (49153609533074427472527827425480826184070659649367155932352941349036144102055183427029446015735134400642641008896957901869387563892676463893149270416556032000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-20752369234079215599482507570148508177321718923366425836864843529252928479896211911598392747467866279499845320108595828738744443537349124848425890622560329466111 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 103082590539506101722866678341001965593576152024989629797845835656013847675913232034361656770790968578576515877090273057821189868392654231606445778752621315620864) * (49153609533074427472527827425480826184070659649367155932352941349036144102055183427029446015735134400642641008896957901869387563892676463893149270416556032000000000000000000000 : Int) = (24175185090634694317707259998318504208534641985153014214293762710500993401471161721747878856913980230734223689867351711037489348823254325045919581784191784787777587612832512501 : Int) * 103082590539506101722866678341001965593576152024989629797845835656013847675913232034361656770790968578576515877090273057821189868392654231606445778752621315620864 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G013082P07LogY * q11EdgeS002G013082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS002G013082P07LogY) * q11EdgeS002G013082P07LogP6) / ((1 : Rat) - (q11EdgeS002G013082P07LogY ^ 2))))) + ((q11EdgeS002G013082P07LogUp - q11EdgeS002G013082P07LogDown) / q11EdgeS002G013082P07LogDown)) + ((q11EdgeS002G013082P07LogK : Rat) * L2.hi)) = N3.frac (24175185090634694317707259998318504208534641985153014214293762710500993401471161721747878856913980230734223689867351711037489348823254325045919581784191784787777587612832512501) (49153609533074427472527827425480826184070659649367155932352941349036144102055183427029446015735134400642641008896957901869387563892676463893149270416556032000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (147460828599223282417583482276442478552211978948101467797058824047108432306165550281088338047205403201927923026690873705608162691678029391679447811249668096000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (540772027999 : Int) * 147460828599223282417583482276442478552211978948101467797058824047108432306165550281088338047205403201927923026690873705608162691678029391679447811249668096000000000000000000000 ≤ (72525555271677945039200007632942855657856734123475614520883710167591320420511328054828029563499485154953356674814339648704058166654694703409657850034102784284882875879298650657 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 105962431715325233812351675810135796399991985054659264917598826626846030877557498458232393643661745110635309886224765288431143367855150632248066671196343063555826685118441848832 rfl
  have hInt115 : (72525555271677945039200007632942855657856734123475614520883710167591320420511328054828029563499485154953356674814339648704058166654694703409657850034102784284882875879298650657 : Int) * 1099511627776 < ((540772027999 : Int)+1) * 147460828599223282417583482276442478552211978948101467797058824047108432306165550281088338047205403201927923026690873705608162691678029391679447811249668096000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 41498396883898048605231806466306682152219993893442202879459997420262401428608051822855944403543658091292613140466108417177019323822878759431381140053325032444173314881558151167 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G013082P07LogY * q11EdgeS002G013082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS002G013082P07LogY) * q11EdgeS002G013082P07LogP6) / ((1 : Rat) - (q11EdgeS002G013082P07LogY ^ 2))))) + ((q11EdgeS002G013082P07LogK : Rat) * L2.lo))) = N3.frac (540772027999) 1099511627776 := root129_rdn_cert (540772027999 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (49153609533074427472527827425480826184070659649367155932352941349036144102055183427029446015735134400642641008896957901869387563892676463893149270416556032000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((540772028002 : Int)-1) * 49153609533074427472527827425480826184070659649367155932352941349036144102055183427029446015735134400642641008896957901869387563892676463893149270416556032000000000000000000000 < (24175185090634694317707259998318504208534641985153014214293762710500993401471161721747878856913980230734223689867351711037489348823254325045919581784191784787777587612832512501 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19894013451625190220216507126558020710866193410902663051152670598935443951994340768106608801849736819936268687698037738827019761611462580555308165886558033635929886030378827775 rfl
  have hInt119 : (24175185090634694317707259998318504208534641985153014214293762710500993401471161721747878856913980230734223689867351711037489348823254325045919581784191784787777587612832512501 : Int) * 1099511627776 ≤ (540772028002 : Int) * 49153609533074427472527827425480826184070659649367155932352941349036144102055183427029446015735134400642641008896957901869387563892676463893149270416556032000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29259596081449237252311320298922805473204466238464492881200270750100700150060842658922837213885397580706372321198920163042367802281213883337841104529997998364070113969621172224 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G013082P07LogY * q11EdgeS002G013082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS002G013082P07LogY) * q11EdgeS002G013082P07LogP6) / ((1 : Rat) - (q11EdgeS002G013082P07LogY ^ 2))))) + ((q11EdgeS002G013082P07LogUp - q11EdgeS002G013082P07LogDown) / q11EdgeS002G013082P07LogDown)) + ((q11EdgeS002G013082P07LogK : Rat) * L2.hi))) = N3.frac (540772028002) 1099511627776 := root129_rup_cert (540772028002 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G013082P07LogPositive.lo = N3.frac (540772027999) (1099511627776) := rfl
  have hBridge122 : q11EdgeS002G013082P07LogPositive.hi = N3.frac (270386014001) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (540772027999 : Int) * 1099511627776 = (540772027999 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G013082P07LogY * q11EdgeS002G013082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS002G013082P07LogY) * q11EdgeS002G013082P07LogP6) / ((1 : Rat) - (q11EdgeS002G013082P07LogY ^ 2))))) + ((q11EdgeS002G013082P07LogK : Rat) * L2.lo))) = q11EdgeS002G013082P07LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (540772028002 : Int) * 549755813888 = (270386014001 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G013082P07LogY * q11EdgeS002G013082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS002G013082P07LogY) * q11EdgeS002G013082P07LogP6) / ((1 : Rat) - (q11EdgeS002G013082P07LogY ^ 2))))) + ((q11EdgeS002G013082P07LogUp - q11EdgeS002G013082P07LogDown) / q11EdgeS002G013082P07LogDown)) + ((q11EdgeS002G013082P07LogK : Rat) * L2.hi))) = q11EdgeS002G013082P07LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G013082P07LogValue : QI := ⟨((540772027999 : Rat) / 1099511627776), ((270386014001 : Rat) / 549755813888)⟩
theorem q11EdgeS002G013082P07LogValue_exact : logI q11EdgeS002G013082P07LogArgument = q11EdgeS002G013082P07LogValue := by
  refine q11LogI082_exact q11EdgeS002G013082P07LogArgument q11EdgeS002G013082P07LogK q11EdgeS002G013082P07LogPositive q11EdgeS002G013082P07LogValue q11EdgeS002G013082P07LogK_exact q11EdgeS002G013082P07LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G013082P07LogArgument = N3.frac (157568602791165943326076446948978329609) (96354263342354344104540436344375390625) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (96354263342354344104540436344375390625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 96354263342354344104540436344375390624 rfl
  have hInt7 : (0 : Int) * 96354263342354344104540436344375390625 < (157568602791165943326076446948978329609 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 157568602791165943326076446948978329608 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G013082P07LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G013082P07LogPositive.lo = N3.frac (540772027999) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G013082P07LogPositive.hi = N3.frac (270386014001) (549755813888) := rfl
  have hBridge11 : q11EdgeS002G013082P07LogValue.lo = N3.frac (540772027999) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G013082P07LogValue.hi = N3.frac (270386014001) (549755813888) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (540772027999 : Int) * 1099511627776 = (540772027999 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G013082P07LogPositive.lo = q11EdgeS002G013082P07LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (270386014001 : Int) * 549755813888 = (270386014001 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS002G013082P07LogPositive.hi = q11EdgeS002G013082P07LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G013082P07AtanMagnitude : Rat := ((12449407216033961603 : Rat) / 1606506383593750000)
def q11EdgeS002G013082P07AtanReduced : Rat := ((1606506383593750000 : Rat) / 12449407216033961603)
def q11EdgeS002G013082P07AtanRatio : Rat := ((-6023381681658961603 : Rat) / 51404135247729596412)
def q11EdgeS002G013082P07AtanDown : Rat := ((-64418729793 : Rat) / 549755813888)
def q11EdgeS002G013082P07AtanUp : Rat := ((-128837459585 : Rat) / 1099511627776)
def q11EdgeS002G013082P07AtanIndex : Nat := 1
theorem q11EdgeS002G013082P07AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G013082P07AtanArgument = q11EdgeS002G013082P07AtanMagnitude := by
  have hBridge1 : q11EdgeS002G013082P07AtanArgument = N3.frac (12449407216033961603) (1606506383593750000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1606506383593750000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1606506383593749999 rfl
  have hInt5 : (0 : Int) * 1606506383593750000 ≤ (12449407216033961603 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12449407216033961603 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G013082P07AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G013082P07AtanMagnitude = N3.frac (12449407216033961603) (1606506383593750000) := rfl
  have hInt8 : (1606506383593750000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1606506383593750000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (12449407216033961603 : Int) * 1606506383593750000 = (12449407216033961603 : Int) * 1606506383593750000 := rfl
  have hBridge11 : q11EdgeS002G013082P07AtanArgument = q11EdgeS002G013082P07AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G013082P07AtanReduced_exact : q11AtanPArg082 q11EdgeS002G013082P07AtanMagnitude = q11EdgeS002G013082P07AtanReduced := by
  have hBridge1 : q11EdgeS002G013082P07AtanMagnitude = N3.frac (12449407216033961603) (1606506383593750000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1606506383593750000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1606506383593749999 rfl
  have hInt5 : (1 : Int) * 1606506383593750000 < (12449407216033961603 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10842900832440211602 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G013082P07AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1606506383593750000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (12449407216033961603 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (12449407216033961603 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1606506383593750000 * (12449407216033961603 : Int) = (1606506383593750000 : Int) * 1 * (12449407216033961603 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G013082P07AtanMagnitude) = N3.frac (1606506383593750000) (12449407216033961603) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G013082P07AtanReduced = N3.frac (1606506383593750000) (12449407216033961603) := rfl
  have hInt14 : (12449407216033961603 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (12449407216033961603 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1606506383593750000 : Int) * 12449407216033961603 = (1606506383593750000 : Int) * 12449407216033961603 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G013082P07AtanMagnitude) = q11EdgeS002G013082P07AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G013082P07AtanIndex_exact : atIdx q11EdgeS002G013082P07AtanReduced = q11EdgeS002G013082P07AtanIndex := by
  have hBridge1 : q11EdgeS002G013082P07AtanReduced = N3.frac (1606506383593750000) (12449407216033961603) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (12449407216033961603 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12449407216033961602 rfl
  have hInt12 : (1 : Int) * 12449407216033961603 ≤ (1606506383593750000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 402643852716038397 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS002G013082P07AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (12449407216033961603 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12449407216033961602 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (1606506383593750000 : Int) * 8 < (3 : Int) * 12449407216033961603 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24496170579351884808 rfl
  have hBridge25 : q11EdgeS002G013082P07AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS002G013082P07AtanIndex]
theorem q11EdgeS002G013082P07AtanRatio_exact : (q11EdgeS002G013082P07AtanReduced - (q11EdgeS002G013082P07AtanIndex : Rat) / 4) / (1 + q11EdgeS002G013082P07AtanReduced * ((q11EdgeS002G013082P07AtanIndex : Rat) / 4)) = q11EdgeS002G013082P07AtanRatio := by
  have hBridge1 : q11EdgeS002G013082P07AtanReduced = N3.frac (1606506383593750000) (12449407216033961603) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS002G013082P07AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS002G013082P07AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS002G013082P07AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G013082P07AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (12449407216033961603 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (49797628864135846412 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1606506383593750000 : Int) * 4 - (1 : Int) * 12449407216033961603) * (49797628864135846412 : Int) = (-6023381681658961603 : Int) * 12449407216033961603 * 4 := rfl
  have hBridge16 : (q11EdgeS002G013082P07AtanReduced - ((q11EdgeS002G013082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (-6023381681658961603) (49797628864135846412) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (12449407216033961603 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (12449407216033961603 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1606506383593750000 : Int) * (1 : Int) * (12449407216033961603 : Int) = (401626595898437500 : Int) * 12449407216033961603 * 4 := rfl
  have hBridge22 : (q11EdgeS002G013082P07AtanReduced * ((q11EdgeS002G013082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (401626595898437500) (12449407216033961603) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (12449407216033961603 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (12449407216033961603 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 12449407216033961603 + (401626595898437500 : Int) * 1) * (12449407216033961603 : Int) = (12851033811932399103 : Int) * 1 * 12449407216033961603 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G013082P07AtanReduced * ((q11EdgeS002G013082P07AtanIndex : Rat) / (4 : Rat)))) = N3.frac (12851033811932399103) (12449407216033961603) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (49797628864135846412 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (12449407216033961603 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (51404135247729596412 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (12851033811932399103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-6023381681658961603 : Int) * 12449407216033961603 * (51404135247729596412 : Int) = (-6023381681658961603 : Int) * 49797628864135846412 * (12851033811932399103 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G013082P07AtanReduced - ((q11EdgeS002G013082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G013082P07AtanReduced * ((q11EdgeS002G013082P07AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-6023381681658961603) (51404135247729596412) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G013082P07AtanRatio = N3.frac (-6023381681658961603) (51404135247729596412) := rfl
  have hInt35 : (51404135247729596412 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (51404135247729596412 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-6023381681658961603 : Int) * 51404135247729596412 = (-6023381681658961603 : Int) * 51404135247729596412 := rfl
  have hBridge38 : ((q11EdgeS002G013082P07AtanReduced - ((q11EdgeS002G013082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G013082P07AtanReduced * ((q11EdgeS002G013082P07AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G013082P07AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G013082P07AtanDown_exact : rdn q11EdgeS002G013082P07AtanRatio = q11EdgeS002G013082P07AtanDown := by
  have hBridge1 : q11EdgeS002G013082P07AtanRatio = N3.frac (-6023381681658961603) (51404135247729596412) := rfl
  have hInt2 : 0 < (51404135247729596412 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-128837459586 : Int) * 51404135247729596412 ≤ (-6023381681658961603 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15654859774728320504 rfl
  have hInt4 : (-6023381681658961603 : Int) * 1099511627776 < ((-128837459586 : Int)+1) * 51404135247729596412 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 35749275473001275907 rfl
  have hBridge5 : (rdn q11EdgeS002G013082P07AtanRatio) = N3.frac (-128837459586) 1099511627776 := root129_rdn_cert (-128837459586 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G013082P07AtanDown = N3.frac (-64418729793) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-128837459586 : Int) * 549755813888 = (-64418729793 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G013082P07AtanRatio) = q11EdgeS002G013082P07AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G013082P07AtanUp_exact : rup q11EdgeS002G013082P07AtanRatio = q11EdgeS002G013082P07AtanUp := by
  have hBridge1 : q11EdgeS002G013082P07AtanRatio = N3.frac (-6023381681658961603) (51404135247729596412) := rfl
  have hInt2 : 0 < (51404135247729596412 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-128837459585 : Int)-1) * 51404135247729596412 < (-6023381681658961603 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15654859774728320503 rfl
  have hInt4 : (-6023381681658961603 : Int) * 1099511627776 ≤ (-128837459585 : Int) * 51404135247729596412 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 35749275473001275908 rfl
  have hBridge5 : (rup q11EdgeS002G013082P07AtanRatio) = N3.frac (-128837459585) 1099511627776 := root129_rup_cert (-128837459585 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G013082P07AtanUp = N3.frac (-128837459585) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-128837459585 : Int) * 1099511627776 = (-128837459585 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G013082P07AtanRatio) = q11EdgeS002G013082P07AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G013082P07AtanH0 : Rat := ((87859837462076598505757097130335088224737025475005178222892619430149092616931236546715801883799327284391891917810080823 : Rat) / (35 * 2 ^ 390))
def q11EdgeS002G013082P07AtanH1 : Rat := ((289647006352051732010001451363579296629739742391235708247126926637604716262695511521570140251099 : Rat) / (105 * 2 ^ 312))
def q11EdgeS002G013082P07AtanH2 : Rat := ((191373629341190826911660418609944682359754897603355362389824535622705463 : Rat) / (35 * 2 ^ 234))
def q11EdgeS002G013082P07AtanH3 : Rat := ((90379328351601159111419024527049895269942727285 : Rat) / (7 * 2 ^ 156))
def q11EdgeS002G013082P07AtanH4 : Rat := ((298836186291539847094213 : Rat) / (9 * 2 ^ 78))
def q11EdgeS002G013082P07AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G013082P07AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G013082P07AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G013082P07AtanP1 : Rat := ((4149772748143545822849 : Rat) / (1 * 2 ^ 78))
def q11EdgeS002G013082P07AtanP2 : Rat := ((17220613861234836591516637241361396490476801 : Rat) / (1 * 2 ^ 156))
def q11EdgeS002G013082P07AtanP3 : Rat := ((71461634107655325702384798934556731761088129392228381191890226049 : Rat) / (1 * 2 ^ 234))
def q11EdgeS002G013082P07AtanP4 : Rat := ((296549541757753387846937944806108885766799930739884707675475423909621030515884319193601 : Rat) / (1 * 2 ^ 312))
def q11EdgeS002G013082P07AtanP5 : Rat := ((1230613206860781474579008074487624941827945281521946876957247301830560913224876768343296719349089619680389249 : Rat) / (1 * 2 ^ 390))
def q11EdgeS002G013082P07AtanP6 : Rat := ((5106765149336406978578900009336319336757233840437351277519908833738286012589839339193403656321118884451691064668452191136318150401 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS002G013082P07AtanH6_exact : hsum (-q11EdgeS002G013082P07AtanDown ^ 2) 6 0 = q11EdgeS002G013082P07AtanH6 := by
  have hBridge1 : q11EdgeS002G013082P07AtanDown = N3.frac (-64418729793) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-64418729793 : Int) * (-64418729793 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4149772748143545822849 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G013082P07AtanDown * q11EdgeS002G013082P07AtanDown) = N3.frac (4149772748143545822849) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G013082P07AtanDown ^ 2) = (q11EdgeS002G013082P07AtanDown * q11EdgeS002G013082P07AtanDown) := pow_two q11EdgeS002G013082P07AtanDown
  have hBridge8 : (q11EdgeS002G013082P07AtanDown ^ 2) = N3.frac (4149772748143545822849) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G013082P07AtanDown ^ 2)) = N3.frac (-4149772748143545822849) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4149772748143545822849) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G013082P07AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G013082P07AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G013082P07AtanH5_exact : hsum (-q11EdgeS002G013082P07AtanDown ^ 2) 5 1 = q11EdgeS002G013082P07AtanH5 := by
  have hBridge1 : q11EdgeS002G013082P07AtanDown = N3.frac (-64418729793) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-64418729793 : Int) * (-64418729793 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4149772748143545822849 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G013082P07AtanDown * q11EdgeS002G013082P07AtanDown) = N3.frac (4149772748143545822849) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G013082P07AtanDown ^ 2) = (q11EdgeS002G013082P07AtanDown * q11EdgeS002G013082P07AtanDown) := pow_two q11EdgeS002G013082P07AtanDown
  have hBridge8 : (q11EdgeS002G013082P07AtanDown ^ 2) = N3.frac (4149772748143545822849) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G013082P07AtanDown ^ 2)) = N3.frac (-4149772748143545822849) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4149772748143545822849) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G013082P07AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G013082P07AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-4149772748143545822849 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G013082P07AtanDown ^ 2)) * q11EdgeS002G013082P07AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G013082P07AtanDown ^ 2)) * q11EdgeS002G013082P07AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G013082P07AtanDown ^ 2)) * q11EdgeS002G013082P07AtanH6)) = q11EdgeS002G013082P07AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G013082P07AtanDown ^ 2) 5 0 q11EdgeS002G013082P07AtanH6 q11EdgeS002G013082P07AtanH5 q11EdgeS002G013082P07AtanH6_exact hBridge33
private theorem root158SharedFracBridge_565f9ca170f046bc : q11EdgeS002G013082P07AtanH4 = N3.frac (298836186291539847094213) (((9 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS002G013082P07AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G013082P07AtanH4_exact : hsum (-q11EdgeS002G013082P07AtanDown ^ 2) 4 2 = q11EdgeS002G013082P07AtanH4 := by
  have hBridge1 : q11EdgeS002G013082P07AtanDown = N3.frac (-64418729793) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-64418729793 : Int) * (-64418729793 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4149772748143545822849 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G013082P07AtanDown * q11EdgeS002G013082P07AtanDown) = N3.frac (4149772748143545822849) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G013082P07AtanDown ^ 2) = (q11EdgeS002G013082P07AtanDown * q11EdgeS002G013082P07AtanDown) := pow_two q11EdgeS002G013082P07AtanDown
  have hBridge8 : (q11EdgeS002G013082P07AtanDown ^ 2) = N3.frac (4149772748143545822849) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G013082P07AtanDown ^ 2)) = N3.frac (-4149772748143545822849) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4149772748143545822849) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G013082P07AtanH4 = N3.frac (298836186291539847094213) (((9 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_565f9ca170f046bc
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G013082P07AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-4149772748143545822849 : Int) * (1 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (-377252068013049620259 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G013082P07AtanDown ^ 2)) * q11EdgeS002G013082P07AtanH5) = N3.frac (-377252068013049620259) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 78 : Nat) : Int) + (-377252068013049620259 : Int) * 9) * (((9 * 2 ^ 78 : Nat) : Int) : Int) = (298836186291539847094213 : Int) * 9 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G013082P07AtanDown ^ 2)) * q11EdgeS002G013082P07AtanH5)) = N3.frac (298836186291539847094213) (((9 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (298836186291539847094213 : Int) * ((9 * 2 ^ 78 : Nat) : Int) = (298836186291539847094213 : Int) * ((9 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G013082P07AtanDown ^ 2)) * q11EdgeS002G013082P07AtanH5)) = q11EdgeS002G013082P07AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G013082P07AtanDown ^ 2) 4 1 q11EdgeS002G013082P07AtanH5 q11EdgeS002G013082P07AtanH4 q11EdgeS002G013082P07AtanH5_exact hBridge33
private theorem root158SharedFracBridge_89bf74faca30c2b0 : q11EdgeS002G013082P07AtanH3 = N3.frac (90379328351601159111419024527049895269942727285) (((7 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS002G013082P07AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G013082P07AtanH3_exact : hsum (-q11EdgeS002G013082P07AtanDown ^ 2) 3 3 = q11EdgeS002G013082P07AtanH3 := by
  have hBridge1 : q11EdgeS002G013082P07AtanDown = N3.frac (-64418729793) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-64418729793 : Int) * (-64418729793 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4149772748143545822849 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G013082P07AtanDown * q11EdgeS002G013082P07AtanDown) = N3.frac (4149772748143545822849) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G013082P07AtanDown ^ 2) = (q11EdgeS002G013082P07AtanDown * q11EdgeS002G013082P07AtanDown) := pow_two q11EdgeS002G013082P07AtanDown
  have hBridge8 : (q11EdgeS002G013082P07AtanDown ^ 2) = N3.frac (4149772748143545822849) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G013082P07AtanDown ^ 2)) = N3.frac (-4149772748143545822849) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4149772748143545822849) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G013082P07AtanH3 = N3.frac (90379328351601159111419024527049895269942727285) (((7 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_89bf74faca30c2b0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G013082P07AtanH4 = N3.frac (298836186291539847094213) (((9 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_565f9ca170f046bc
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-4149772748143545822849 : Int) * (298836186291539847094213 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (-137789140225753325187325359673970494079008093 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((9 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G013082P07AtanDown ^ 2)) * q11EdgeS002G013082P07AtanH4) = N3.frac (-137789140225753325187325359673970494079008093) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((7 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 156 : Nat) : Int) + (-137789140225753325187325359673970494079008093 : Int) * 7) * (((7 * 2 ^ 156 : Nat) : Int) : Int) = (90379328351601159111419024527049895269942727285 : Int) * 7 * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G013082P07AtanDown ^ 2)) * q11EdgeS002G013082P07AtanH4)) = N3.frac (90379328351601159111419024527049895269942727285) (((7 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((7 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt31 : (((7 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt32 : (90379328351601159111419024527049895269942727285 : Int) * ((7 * 2 ^ 156 : Nat) : Int) = (90379328351601159111419024527049895269942727285 : Int) * ((7 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G013082P07AtanDown ^ 2)) * q11EdgeS002G013082P07AtanH4)) = q11EdgeS002G013082P07AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G013082P07AtanDown ^ 2) 3 2 q11EdgeS002G013082P07AtanH4 q11EdgeS002G013082P07AtanH3 q11EdgeS002G013082P07AtanH4_exact hBridge33
private theorem root158SharedFracBridge_fef7f0f12202c8b9 : q11EdgeS002G013082P07AtanH2 = N3.frac (191373629341190826911660418609944682359754897603355362389824535622705463) (((35 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS002G013082P07AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G013082P07AtanH2_exact : hsum (-q11EdgeS002G013082P07AtanDown ^ 2) 2 4 = q11EdgeS002G013082P07AtanH2 := by
  have hBridge1 : q11EdgeS002G013082P07AtanDown = N3.frac (-64418729793) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-64418729793 : Int) * (-64418729793 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4149772748143545822849 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G013082P07AtanDown * q11EdgeS002G013082P07AtanDown) = N3.frac (4149772748143545822849) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G013082P07AtanDown ^ 2) = (q11EdgeS002G013082P07AtanDown * q11EdgeS002G013082P07AtanDown) := pow_two q11EdgeS002G013082P07AtanDown
  have hBridge8 : (q11EdgeS002G013082P07AtanDown ^ 2) = N3.frac (4149772748143545822849) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G013082P07AtanDown ^ 2)) = N3.frac (-4149772748143545822849) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4149772748143545822849) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G013082P07AtanH2 = N3.frac (191373629341190826911660418609944682359754897603355362389824535622705463) (((35 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_fef7f0f12202c8b9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G013082P07AtanH3 = N3.frac (90379328351601159111419024527049895269942727285) (((7 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_89bf74faca30c2b0
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((7 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt22 : (((7 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt23 : (-4149772748143545822849 : Int) * (90379328351601159111419024527049895269942727285 : Int) * (((7 * 2 ^ 234 : Nat) : Int) : Int) = (-375053673788991827302549106762406061775230723483092230945228528734965 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((7 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G013082P07AtanDown ^ 2)) * q11EdgeS002G013082P07AtanH3) = N3.frac (-375053673788991827302549106762406061775230723483092230945228528734965) (((7 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((7 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt27 : (((35 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt28 : ((1 : Int) * ((7 * 2 ^ 234 : Nat) : Int) + (-375053673788991827302549106762406061775230723483092230945228528734965 : Int) * 5) * (((35 * 2 ^ 234 : Nat) : Int) : Int) = (191373629341190826911660418609944682359754897603355362389824535622705463 : Int) * 5 * ((7 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G013082P07AtanDown ^ 2)) * q11EdgeS002G013082P07AtanH3)) = N3.frac (191373629341190826911660418609944682359754897603355362389824535622705463) (((35 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((35 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt31 : (((35 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt32 : (191373629341190826911660418609944682359754897603355362389824535622705463 : Int) * ((35 * 2 ^ 234 : Nat) : Int) = (191373629341190826911660418609944682359754897603355362389824535622705463 : Int) * ((35 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G013082P07AtanDown ^ 2)) * q11EdgeS002G013082P07AtanH3)) = q11EdgeS002G013082P07AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G013082P07AtanDown ^ 2) 2 3 q11EdgeS002G013082P07AtanH3 q11EdgeS002G013082P07AtanH2 q11EdgeS002G013082P07AtanH3_exact hBridge33
private theorem root158SharedFracBridge_8ef360e1e7791137 : q11EdgeS002G013082P07AtanH1 = N3.frac (289647006352051732010001451363579296629739742391235708247126926637604716262695511521570140251099) (((105 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS002G013082P07AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G013082P07AtanH1_exact : hsum (-q11EdgeS002G013082P07AtanDown ^ 2) 1 5 = q11EdgeS002G013082P07AtanH1 := by
  have hBridge1 : q11EdgeS002G013082P07AtanDown = N3.frac (-64418729793) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-64418729793 : Int) * (-64418729793 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4149772748143545822849 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G013082P07AtanDown * q11EdgeS002G013082P07AtanDown) = N3.frac (4149772748143545822849) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G013082P07AtanDown ^ 2) = (q11EdgeS002G013082P07AtanDown * q11EdgeS002G013082P07AtanDown) := pow_two q11EdgeS002G013082P07AtanDown
  have hBridge8 : (q11EdgeS002G013082P07AtanDown ^ 2) = N3.frac (4149772748143545822849) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G013082P07AtanDown ^ 2)) = N3.frac (-4149772748143545822849) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4149772748143545822849) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G013082P07AtanH1 = N3.frac (289647006352051732010001451363579296629739742391235708247126926637604716262695511521570140251099) (((105 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_8ef360e1e7791137
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G013082P07AtanH2 = N3.frac (191373629341190826911660418609944682359754897603355362389824535622705463) (((35 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_fef7f0f12202c8b9
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((35 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt22 : (((35 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt23 : (-4149772748143545822849 : Int) * (191373629341190826911660418609944682359754897603355362389824535622705463 : Int) * (((35 * 2 ^ 312 : Nat) : Int) : Int) = (-794157071753397772480974175596385512866255508237637548023389393946462290458812892293902524087 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((35 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G013082P07AtanDown ^ 2)) * q11EdgeS002G013082P07AtanH2) = N3.frac (-794157071753397772480974175596385512866255508237637548023389393946462290458812892293902524087) (((35 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((35 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt27 : (((105 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt28 : ((1 : Int) * ((35 * 2 ^ 312 : Nat) : Int) + (-794157071753397772480974175596385512866255508237637548023389393946462290458812892293902524087 : Int) * 3) * (((105 * 2 ^ 312 : Nat) : Int) : Int) = (289647006352051732010001451363579296629739742391235708247126926637604716262695511521570140251099 : Int) * 3 * ((35 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G013082P07AtanDown ^ 2)) * q11EdgeS002G013082P07AtanH2)) = N3.frac (289647006352051732010001451363579296629739742391235708247126926637604716262695511521570140251099) (((105 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((105 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt31 : (((105 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt32 : (289647006352051732010001451363579296629739742391235708247126926637604716262695511521570140251099 : Int) * ((105 * 2 ^ 312 : Nat) : Int) = (289647006352051732010001451363579296629739742391235708247126926637604716262695511521570140251099 : Int) * ((105 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G013082P07AtanDown ^ 2)) * q11EdgeS002G013082P07AtanH2)) = q11EdgeS002G013082P07AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G013082P07AtanDown ^ 2) 1 4 q11EdgeS002G013082P07AtanH2 q11EdgeS002G013082P07AtanH1 q11EdgeS002G013082P07AtanH2_exact hBridge33
private theorem root158SharedFracBridge_f2b62a18067958da : q11EdgeS002G013082P07AtanH0 = N3.frac (87859837462076598505757097130335088224737025475005178222892619430149092616931236546715801883799327284391891917810080823) (((35 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS002G013082P07AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G013082P07AtanH0_exact : hsum (-q11EdgeS002G013082P07AtanDown ^ 2) 0 6 = q11EdgeS002G013082P07AtanH0 := by
  have hBridge1 : q11EdgeS002G013082P07AtanDown = N3.frac (-64418729793) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-64418729793 : Int) * (-64418729793 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4149772748143545822849 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G013082P07AtanDown * q11EdgeS002G013082P07AtanDown) = N3.frac (4149772748143545822849) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G013082P07AtanDown ^ 2) = (q11EdgeS002G013082P07AtanDown * q11EdgeS002G013082P07AtanDown) := pow_two q11EdgeS002G013082P07AtanDown
  have hBridge8 : (q11EdgeS002G013082P07AtanDown ^ 2) = N3.frac (4149772748143545822849) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G013082P07AtanDown ^ 2)) = N3.frac (-4149772748143545822849) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4149772748143545822849) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G013082P07AtanH0 = N3.frac (87859837462076598505757097130335088224737025475005178222892619430149092616931236546715801883799327284391891917810080823) (((35 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_f2b62a18067958da
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G013082P07AtanH1 = N3.frac (289647006352051732010001451363579296629739742391235708247126926637604716262695511521570140251099) (((105 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_8ef360e1e7791137
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((105 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt22 : (((35 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt23 : (-4149772748143545822849 : Int) * (289647006352051732010001451363579296629739742391235708247126926637604716262695511521570140251099 : Int) * (((35 * 2 ^ 390 : Nat) : Int) : Int) = (-400656417847034929747952693986606698641590490837422313311557795361324151222515222852154527142883751014954780477187017 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((105 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G013082P07AtanDown ^ 2)) * q11EdgeS002G013082P07AtanH1) = N3.frac (-400656417847034929747952693986606698641590490837422313311557795361324151222515222852154527142883751014954780477187017) (((35 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((35 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt27 : (((35 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt28 : ((1 : Int) * ((35 * 2 ^ 390 : Nat) : Int) + (-400656417847034929747952693986606698641590490837422313311557795361324151222515222852154527142883751014954780477187017 : Int) * 1) * (((35 * 2 ^ 390 : Nat) : Int) : Int) = (87859837462076598505757097130335088224737025475005178222892619430149092616931236546715801883799327284391891917810080823 : Int) * 1 * ((35 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G013082P07AtanDown ^ 2)) * q11EdgeS002G013082P07AtanH1)) = N3.frac (87859837462076598505757097130335088224737025475005178222892619430149092616931236546715801883799327284391891917810080823) (((35 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((35 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt31 : (((35 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt32 : (87859837462076598505757097130335088224737025475005178222892619430149092616931236546715801883799327284391891917810080823 : Int) * ((35 * 2 ^ 390 : Nat) : Int) = (87859837462076598505757097130335088224737025475005178222892619430149092616931236546715801883799327284391891917810080823 : Int) * ((35 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G013082P07AtanDown ^ 2)) * q11EdgeS002G013082P07AtanH1)) = q11EdgeS002G013082P07AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G013082P07AtanDown ^ 2) 0 5 q11EdgeS002G013082P07AtanH1 q11EdgeS002G013082P07AtanH0 q11EdgeS002G013082P07AtanH1_exact hBridge33
theorem q11EdgeS002G013082P07AtanP0_exact : (q11EdgeS002G013082P07AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G013082P07AtanP0 := by
  have hBridge1 : q11EdgeS002G013082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G013082P07AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_f3c5126d3384f940 : q11EdgeS002G013082P07AtanP1 = N3.frac (4149772748143545822849) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS002G013082P07AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G013082P07AtanP1_exact : (q11EdgeS002G013082P07AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G013082P07AtanP1 := by
  have hBridge1 : q11EdgeS002G013082P07AtanP1 = N3.frac (4149772748143545822849) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_f3c5126d3384f940
  have hBridge2 : q11EdgeS002G013082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G013082P07AtanDown = N3.frac (-64418729793) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-64418729793 : Int) * (-64418729793 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4149772748143545822849 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G013082P07AtanDown * q11EdgeS002G013082P07AtanDown) = N3.frac (4149772748143545822849) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G013082P07AtanDown ^ 2) = (q11EdgeS002G013082P07AtanDown * q11EdgeS002G013082P07AtanDown) := pow_two q11EdgeS002G013082P07AtanDown
  have hBridge10 : (q11EdgeS002G013082P07AtanDown ^ 2) = N3.frac (4149772748143545822849) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (4149772748143545822849 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4149772748143545822849 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G013082P07AtanP0 * (q11EdgeS002G013082P07AtanDown ^ 2)) = N3.frac (4149772748143545822849) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4149772748143545822849 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (4149772748143545822849 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G013082P07AtanP0 * (q11EdgeS002G013082P07AtanDown ^ 2)) = q11EdgeS002G013082P07AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G013082P07AtanDown ^ 2) 0 q11EdgeS002G013082P07AtanP0 q11EdgeS002G013082P07AtanP1 q11EdgeS002G013082P07AtanP0_exact hBridge19
private theorem root158SharedFracBridge_bfeedcfce65511cf : q11EdgeS002G013082P07AtanP2 = N3.frac (17220613861234836591516637241361396490476801) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS002G013082P07AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G013082P07AtanP2_exact : (q11EdgeS002G013082P07AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G013082P07AtanP2 := by
  have hBridge1 : q11EdgeS002G013082P07AtanP2 = N3.frac (17220613861234836591516637241361396490476801) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_bfeedcfce65511cf
  have hBridge2 : q11EdgeS002G013082P07AtanP1 = N3.frac (4149772748143545822849) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_f3c5126d3384f940
  have hBridge3 : q11EdgeS002G013082P07AtanDown = N3.frac (-64418729793) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-64418729793 : Int) * (-64418729793 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4149772748143545822849 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G013082P07AtanDown * q11EdgeS002G013082P07AtanDown) = N3.frac (4149772748143545822849) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G013082P07AtanDown ^ 2) = (q11EdgeS002G013082P07AtanDown * q11EdgeS002G013082P07AtanDown) := pow_two q11EdgeS002G013082P07AtanDown
  have hBridge10 : (q11EdgeS002G013082P07AtanDown ^ 2) = N3.frac (4149772748143545822849) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4149772748143545822849 : Int) * (4149772748143545822849 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (17220613861234836591516637241361396490476801 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G013082P07AtanP1 * (q11EdgeS002G013082P07AtanDown ^ 2)) = N3.frac (17220613861234836591516637241361396490476801) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (17220613861234836591516637241361396490476801 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (17220613861234836591516637241361396490476801 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G013082P07AtanP1 * (q11EdgeS002G013082P07AtanDown ^ 2)) = q11EdgeS002G013082P07AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G013082P07AtanDown ^ 2) 1 q11EdgeS002G013082P07AtanP1 q11EdgeS002G013082P07AtanP2 q11EdgeS002G013082P07AtanP1_exact hBridge19
private theorem root158SharedFracBridge_bd15c162bad654bc : q11EdgeS002G013082P07AtanP3 = N3.frac (71461634107655325702384798934556731761088129392228381191890226049) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS002G013082P07AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G013082P07AtanP3_exact : (q11EdgeS002G013082P07AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G013082P07AtanP3 := by
  have hBridge1 : q11EdgeS002G013082P07AtanP3 = N3.frac (71461634107655325702384798934556731761088129392228381191890226049) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_bd15c162bad654bc
  have hBridge2 : q11EdgeS002G013082P07AtanP2 = N3.frac (17220613861234836591516637241361396490476801) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_bfeedcfce65511cf
  have hBridge3 : q11EdgeS002G013082P07AtanDown = N3.frac (-64418729793) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-64418729793 : Int) * (-64418729793 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4149772748143545822849 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G013082P07AtanDown * q11EdgeS002G013082P07AtanDown) = N3.frac (4149772748143545822849) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G013082P07AtanDown ^ 2) = (q11EdgeS002G013082P07AtanDown * q11EdgeS002G013082P07AtanDown) := pow_two q11EdgeS002G013082P07AtanDown
  have hBridge10 : (q11EdgeS002G013082P07AtanDown ^ 2) = N3.frac (4149772748143545822849) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (17220613861234836591516637241361396490476801 : Int) * (4149772748143545822849 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (71461634107655325702384798934556731761088129392228381191890226049 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G013082P07AtanP2 * (q11EdgeS002G013082P07AtanDown ^ 2)) = N3.frac (71461634107655325702384798934556731761088129392228381191890226049) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (71461634107655325702384798934556731761088129392228381191890226049 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (71461634107655325702384798934556731761088129392228381191890226049 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G013082P07AtanP2 * (q11EdgeS002G013082P07AtanDown ^ 2)) = q11EdgeS002G013082P07AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G013082P07AtanDown ^ 2) 2 q11EdgeS002G013082P07AtanP2 q11EdgeS002G013082P07AtanP3 q11EdgeS002G013082P07AtanP2_exact hBridge19
private theorem root158SharedFracBridge_d1d62036375f043c : q11EdgeS002G013082P07AtanP4 = N3.frac (296549541757753387846937944806108885766799930739884707675475423909621030515884319193601) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS002G013082P07AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G013082P07AtanP4_exact : (q11EdgeS002G013082P07AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G013082P07AtanP4 := by
  have hBridge1 : q11EdgeS002G013082P07AtanP4 = N3.frac (296549541757753387846937944806108885766799930739884707675475423909621030515884319193601) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_d1d62036375f043c
  have hBridge2 : q11EdgeS002G013082P07AtanP3 = N3.frac (71461634107655325702384798934556731761088129392228381191890226049) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_bd15c162bad654bc
  have hBridge3 : q11EdgeS002G013082P07AtanDown = N3.frac (-64418729793) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-64418729793 : Int) * (-64418729793 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4149772748143545822849 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G013082P07AtanDown * q11EdgeS002G013082P07AtanDown) = N3.frac (4149772748143545822849) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G013082P07AtanDown ^ 2) = (q11EdgeS002G013082P07AtanDown * q11EdgeS002G013082P07AtanDown) := pow_two q11EdgeS002G013082P07AtanDown
  have hBridge10 : (q11EdgeS002G013082P07AtanDown ^ 2) = N3.frac (4149772748143545822849) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (71461634107655325702384798934556731761088129392228381191890226049 : Int) * (4149772748143545822849 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (296549541757753387846937944806108885766799930739884707675475423909621030515884319193601 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G013082P07AtanP3 * (q11EdgeS002G013082P07AtanDown ^ 2)) = N3.frac (296549541757753387846937944806108885766799930739884707675475423909621030515884319193601) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (296549541757753387846937944806108885766799930739884707675475423909621030515884319193601 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (296549541757753387846937944806108885766799930739884707675475423909621030515884319193601 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G013082P07AtanP3 * (q11EdgeS002G013082P07AtanDown ^ 2)) = q11EdgeS002G013082P07AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G013082P07AtanDown ^ 2) 3 q11EdgeS002G013082P07AtanP3 q11EdgeS002G013082P07AtanP4 q11EdgeS002G013082P07AtanP3_exact hBridge19
private theorem root158SharedFracBridge_8726bfa3b6d2c565 : q11EdgeS002G013082P07AtanP5 = N3.frac (1230613206860781474579008074487624941827945281521946876957247301830560913224876768343296719349089619680389249) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS002G013082P07AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G013082P07AtanP5_exact : (q11EdgeS002G013082P07AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G013082P07AtanP5 := by
  have hBridge1 : q11EdgeS002G013082P07AtanP5 = N3.frac (1230613206860781474579008074487624941827945281521946876957247301830560913224876768343296719349089619680389249) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_8726bfa3b6d2c565
  have hBridge2 : q11EdgeS002G013082P07AtanP4 = N3.frac (296549541757753387846937944806108885766799930739884707675475423909621030515884319193601) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_d1d62036375f043c
  have hBridge3 : q11EdgeS002G013082P07AtanDown = N3.frac (-64418729793) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-64418729793 : Int) * (-64418729793 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4149772748143545822849 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G013082P07AtanDown * q11EdgeS002G013082P07AtanDown) = N3.frac (4149772748143545822849) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G013082P07AtanDown ^ 2) = (q11EdgeS002G013082P07AtanDown * q11EdgeS002G013082P07AtanDown) := pow_two q11EdgeS002G013082P07AtanDown
  have hBridge10 : (q11EdgeS002G013082P07AtanDown ^ 2) = N3.frac (4149772748143545822849) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (296549541757753387846937944806108885766799930739884707675475423909621030515884319193601 : Int) * (4149772748143545822849 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (1230613206860781474579008074487624941827945281521946876957247301830560913224876768343296719349089619680389249 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G013082P07AtanP4 * (q11EdgeS002G013082P07AtanDown ^ 2)) = N3.frac (1230613206860781474579008074487624941827945281521946876957247301830560913224876768343296719349089619680389249) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1230613206860781474579008074487624941827945281521946876957247301830560913224876768343296719349089619680389249 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (1230613206860781474579008074487624941827945281521946876957247301830560913224876768343296719349089619680389249 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G013082P07AtanP4 * (q11EdgeS002G013082P07AtanDown ^ 2)) = q11EdgeS002G013082P07AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G013082P07AtanDown ^ 2) 4 q11EdgeS002G013082P07AtanP4 q11EdgeS002G013082P07AtanP5 q11EdgeS002G013082P07AtanP4_exact hBridge19
private theorem root158SharedFracBridge_719373537fe8486d : q11EdgeS002G013082P07AtanP6 = N3.frac (5106765149336406978578900009336319336757233840437351277519908833738286012589839339193403656321118884451691064668452191136318150401) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS002G013082P07AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G013082P07AtanP6_exact : (q11EdgeS002G013082P07AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G013082P07AtanP6 := by
  have hBridge1 : q11EdgeS002G013082P07AtanP6 = N3.frac (5106765149336406978578900009336319336757233840437351277519908833738286012589839339193403656321118884451691064668452191136318150401) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_719373537fe8486d
  have hBridge2 : q11EdgeS002G013082P07AtanP5 = N3.frac (1230613206860781474579008074487624941827945281521946876957247301830560913224876768343296719349089619680389249) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_8726bfa3b6d2c565
  have hBridge3 : q11EdgeS002G013082P07AtanDown = N3.frac (-64418729793) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-64418729793 : Int) * (-64418729793 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4149772748143545822849 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G013082P07AtanDown * q11EdgeS002G013082P07AtanDown) = N3.frac (4149772748143545822849) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G013082P07AtanDown ^ 2) = (q11EdgeS002G013082P07AtanDown * q11EdgeS002G013082P07AtanDown) := pow_two q11EdgeS002G013082P07AtanDown
  have hBridge10 : (q11EdgeS002G013082P07AtanDown ^ 2) = N3.frac (4149772748143545822849) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1230613206860781474579008074487624941827945281521946876957247301830560913224876768343296719349089619680389249 : Int) * (4149772748143545822849 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (5106765149336406978578900009336319336757233840437351277519908833738286012589839339193403656321118884451691064668452191136318150401 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G013082P07AtanP5 * (q11EdgeS002G013082P07AtanDown ^ 2)) = N3.frac (5106765149336406978578900009336319336757233840437351277519908833738286012589839339193403656321118884451691064668452191136318150401) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5106765149336406978578900009336319336757233840437351277519908833738286012589839339193403656321118884451691064668452191136318150401 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (5106765149336406978578900009336319336757233840437351277519908833738286012589839339193403656321118884451691064668452191136318150401 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G013082P07AtanP5 * (q11EdgeS002G013082P07AtanDown ^ 2)) = q11EdgeS002G013082P07AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G013082P07AtanDown ^ 2) 5 q11EdgeS002G013082P07AtanP5 q11EdgeS002G013082P07AtanP6 q11EdgeS002G013082P07AtanP5_exact hBridge19
def q11EdgeS002G013082P07AtanSeries : QI := ⟨((-22237479808548050293782219295721103110843788902532728950949843288065064332849181598209795669666902435186992436703157427951772582280532732131486512472193763 : Rat) / (455 * 2 ^ 507)), ((-22237479808351634167490230213940656986257063110054851311198500991351749667721132319554806619166584592671214408254544729933600049259398553237825343772362013 : Rat) / (455 * 2 ^ 507))⟩
def q11EdgeS002G013082P07AtanShifted : QI := ⟨((2333241308926806776589141939238876851736389693444282608329140296301305290887358325472105286565615072075201815443711340936680702016628166519514496643807525957785892698253 : Rat) / (43392181396484375 * 2 ^ 507)), ((2333241308945538478122771701868213087698862812070338935100069324071959096792420338832207626797084639819321586333254303415614781567210325177047645861632126233097525512051 : Rat) / (43392181396484375 * 2 ^ 507))⟩
def q11EdgeS002G013082P07AtanPositive : QI := ⟨((26225506543677983028413499984558306079719254905550111859328323893593732430522602019280913264365379049178415582717917934602048688410560665253507628535926152037258524899469 : Rat) / (43392181396484375 * 2 ^ 507)), ((26225506543696714730038035064972844009459560135507745188922652099278790196340682683305306429631280191780438667328669783281156928195398184769756222805531627180689327638387 : Rat) / (43392181396484375 * 2 ^ 507))⟩
def q11EdgeS002G013082P07AtanValue : QI := ⟨((1586004542507 : Rat) / 1099511627776), ((1586004542509 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_9b5151275c4998a9 : q11EdgeS002G013082P07AtanSeries.lo = N3.frac (-22237479808548050293782219295721103110843788902532728950949843288065064332849181598209795669666902435186992436703157427951772582280532732131486512472193763) (((455 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G013082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2b3938592b13f916 : q11EdgeS002G013082P07AtanSeries.hi = N3.frac (-22237479808351634167490230213940656986257063110054851311198500991351749667721132319554806619166584592671214408254544729933600049259398553237825343772362013) (((455 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G013082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G013082P07AtanSeries_exact : atser q11EdgeS002G013082P07AtanRatio = q11EdgeS002G013082P07AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G013082P07AtanRatio q11EdgeS002G013082P07AtanDown q11EdgeS002G013082P07AtanUp q11EdgeS002G013082P07AtanH0 q11EdgeS002G013082P07AtanP6 q11EdgeS002G013082P07AtanSeries
    q11EdgeS002G013082P07AtanDown_exact q11EdgeS002G013082P07AtanUp_exact q11EdgeS002G013082P07AtanH0_exact q11EdgeS002G013082P07AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G013082P07AtanDown = N3.frac (-64418729793) (549755813888) := rfl
  have hBridge5 : q11EdgeS002G013082P07AtanUp = N3.frac (-128837459585) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G013082P07AtanH0 = N3.frac (87859837462076598505757097130335088224737025475005178222892619430149092616931236546715801883799327284391891917810080823) (((35 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_f2b62a18067958da
  have hBridge7 : q11EdgeS002G013082P07AtanP6 = N3.frac (5106765149336406978578900009336319336757233840437351277519908833738286012589839339193403656321118884451691064668452191136318150401) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_719373537fe8486d
  have hInt8 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-64418729793 : Int) * 1 < (0 : Int) * 549755813888 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 64418729792 rfl
  have hBridge11 : q11EdgeS002G013082P07AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((35 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt14 : (((35 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt15 : (-64418729793 : Int) * (87859837462076598505757097130335088224737025475005178222892619430149092616931236546715801883799327284391891917810080823 : Int) * (((35 * 2 ^ 429 : Nat) : Int) : Int) = (-5659819129126411283810913994931111751896150502556916051216327577924756034994224583964251663115789248568413751773468160828328059639 : Int) * 549755813888 * ((35 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G013082P07AtanDown * q11EdgeS002G013082P07AtanH0) = N3.frac (-5659819129126411283810913994931111751896150502556916051216327577924756034994224583964251663115789248568413751773468160828328059639) (((35 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS002G013082P07AtanDown) = N3.frac (64418729793) (549755813888) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-64418729793) (549755813888))
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (64418729793 : Int) * (5106765149336406978578900009336319336757233840437351277519908833738286012589839339193403656321118884451691064668452191136318150401 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (328971324271411294410553698832601532615725219605249408891178362338580408723976256528781544704528393856923075656789510832349268559563553596993 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS002G013082P07AtanDown) * q11EdgeS002G013082P07AtanP6) = N3.frac (328971324271411294410553698832601532615725219605249408891178362338580408723976256528781544704528393856923075656789510832349268559563553596993) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (328971324271411294410553698832601532615725219605249408891178362338580408723976256528781544704528393856923075656789510832349268559563553596993 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (328971324271411294410553698832601532615725219605249408891178362338580408723976256528781544704528393856923075656789510832349268559563553596993 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS002G013082P07AtanDown) * q11EdgeS002G013082P07AtanP6) / (13 : Rat)) = N3.frac (328971324271411294410553698832601532615725219605249408891178362338580408723976256528781544704528393856923075656789510832349268559563553596993) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((35 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt31 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((455 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt33 : ((-5659819129126411283810913994931111751896150502556916051216327577924756034994224583964251663115789248568413751773468160828328059639 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (328971324271411294410553698832601532615725219605249408891178362338580408723976256528781544704528393856923075656789510832349268559563553596993 : Int) * ((35 * 2 ^ 429 : Nat) : Int)) * (((455 * 2 ^ 507 : Nat) : Int) : Int) = (-22237479808548050293782219295721103110843788902532728950949843288065064332849181598209795669666902435186992436703157427951772582280532732131486512472193763 : Int) * ((35 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS002G013082P07AtanDown * q11EdgeS002G013082P07AtanH0) - (((-q11EdgeS002G013082P07AtanDown) * q11EdgeS002G013082P07AtanP6) / (13 : Rat))) = N3.frac (-22237479808548050293782219295721103110843788902532728950949843288065064332849181598209795669666902435186992436703157427951772582280532732131486512472193763) (((455 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((35 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt36 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((455 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt38 : ((-5659819129126411283810913994931111751896150502556916051216327577924756034994224583964251663115789248568413751773468160828328059639 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (328971324271411294410553698832601532615725219605249408891178362338580408723976256528781544704528393856923075656789510832349268559563553596993 : Int) * ((35 * 2 ^ 429 : Nat) : Int)) * (((455 * 2 ^ 507 : Nat) : Int) : Int) = (-22237479808525022301083220505112364351925506795249628185577475829442681847485480969599117331709887727057675449133172812655797316522268283332317063720404253 : Int) * ((35 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS002G013082P07AtanDown * q11EdgeS002G013082P07AtanH0) + (((-q11EdgeS002G013082P07AtanDown) * q11EdgeS002G013082P07AtanP6) / (13 : Rat))) = N3.frac (-22237479808525022301083220505112364351925506795249628185577475829442681847485480969599117331709887727057675449133172812655797316522268283332317063720404253) (((455 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-128837459585 : Int) * 549755813888 - (-64418729793 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge44 : (q11EdgeS002G013082P07AtanUp - q11EdgeS002G013082P07AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((455 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((455 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt48 : ((-22237479808525022301083220505112364351925506795249628185577475829442681847485480969599117331709887727057675449133172812655797316522268283332317063720404253 : Int) * 1099511627776 + (1 : Int) * ((455 * 2 ^ 507 : Nat) : Int)) * (((455 * 2 ^ 507 : Nat) : Int) : Int) = (-22237479808351634167490230213940656986257063110054851311198500991351749667721132319554806619166584592671214408254544729933600049259398553237825343772362013 : Int) * ((455 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS002G013082P07AtanDown * q11EdgeS002G013082P07AtanH0) + (((-q11EdgeS002G013082P07AtanDown) * q11EdgeS002G013082P07AtanP6) / (13 : Rat))) + (q11EdgeS002G013082P07AtanUp - q11EdgeS002G013082P07AtanDown)) = N3.frac (-22237479808351634167490230213940656986257063110054851311198500991351749667721132319554806619166584592671214408254544729933600049259398553237825343772362013) (((455 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS002G013082P07AtanSeries.lo = N3.frac (-22237479808548050293782219295721103110843788902532728950949843288065064332849181598209795669666902435186992436703157427951772582280532732131486512472193763) (((455 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9b5151275c4998a9
  have hBridge53 : q11EdgeS002G013082P07AtanSeries.hi = N3.frac (-22237479808351634167490230213940656986257063110054851311198500991351749667721132319554806619166584592671214408254544729933600049259398553237825343772362013) (((455 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2b3938592b13f916
  have hInt54 : (((455 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt55 : (((455 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt56 : (-22237479808548050293782219295721103110843788902532728950949843288065064332849181598209795669666902435186992436703157427951772582280532732131486512472193763 : Int) * ((455 * 2 ^ 507 : Nat) : Int) = (-22237479808548050293782219295721103110843788902532728950949843288065064332849181598209795669666902435186992436703157427951772582280532732131486512472193763 : Int) * ((455 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS002G013082P07AtanDown * q11EdgeS002G013082P07AtanH0) - (((-q11EdgeS002G013082P07AtanDown) * q11EdgeS002G013082P07AtanP6) / (13 : Rat))) = q11EdgeS002G013082P07AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((455 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt59 : (((455 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt60 : (-22237479808351634167490230213940656986257063110054851311198500991351749667721132319554806619166584592671214408254544729933600049259398553237825343772362013 : Int) * ((455 * 2 ^ 507 : Nat) : Int) = (-22237479808351634167490230213940656986257063110054851311198500991351749667721132319554806619166584592671214408254544729933600049259398553237825343772362013 : Int) * ((455 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS002G013082P07AtanDown * q11EdgeS002G013082P07AtanH0) + (((-q11EdgeS002G013082P07AtanDown) * q11EdgeS002G013082P07AtanP6) / (13 : Rat))) + (q11EdgeS002G013082P07AtanUp - q11EdgeS002G013082P07AtanDown)) = q11EdgeS002G013082P07AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_634c738b51f49420 : q11EdgeS002G013082P07AtanShifted.lo = N3.frac (2333241308926806776589141939238876851736389693444282608329140296301305290887358325472105286565615072075201815443711340936680702016628166519514496643807525957785892698253) (((43392181396484375 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G013082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_538d9e45dd02b657 : q11EdgeS002G013082P07AtanShifted.hi = N3.frac (2333241308945538478122771701868213087698862812070338935100069324071959096792420338832207626797084639819321586333254303415614781567210325177047645861632126233097525512051) (((43392181396484375 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G013082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G013082P07AtanShifted_exact : atanS q11EdgeS002G013082P07AtanReduced = q11EdgeS002G013082P07AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G013082P07AtanReduced q11EdgeS002G013082P07AtanRatio q11EdgeS002G013082P07AtanIndex q11EdgeS002G013082P07AtanSeries q11EdgeS002G013082P07AtanShifted
    q11EdgeS002G013082P07AtanIndex_exact q11EdgeS002G013082P07AtanRatio_exact q11EdgeS002G013082P07AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS002G013082P07AtanSeries.lo = N3.frac (-22237479808548050293782219295721103110843788902532728950949843288065064332849181598209795669666902435186992436703157427951772582280532732131486512472193763) (((455 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9b5151275c4998a9
  have hBridge9 : q11EdgeS002G013082P07AtanSeries.hi = N3.frac (-22237479808351634167490230213940656986257063110054851311198500991351749667721132319554806619166584592671214408254544729933600049259398553237825343772362013) (((455 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2b3938592b13f916
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((455 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt12 : (((43392181396484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt13 : ((244978663126864154172 : Int) * ((455 * 2 ^ 507 : Nat) : Int) + (-22237479808548050293782219295721103110843788902532728950949843288065064332849181598209795669666902435186992436703157427951772582280532732131486512472193763 : Int) * 1000000000000000000000) * (((43392181396484375 * 2 ^ 507 : Nat) : Int) : Int) = (2333241308926806776589141939238876851736389693444282608329140296301305290887358325472105286565615072075201815443711340936680702016628166519514496643807525957785892698253 : Int) * 1000000000000000000000 * ((455 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS002G013082P07AtanSeries.lo) = N3.frac (2333241308926806776589141939238876851736389693444282608329140296301305290887358325472105286565615072075201815443711340936680702016628166519514496643807525957785892698253) (((43392181396484375 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((455 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt17 : (((43392181396484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt18 : ((244978663126864154174 : Int) * ((455 * 2 ^ 507 : Nat) : Int) + (-22237479808351634167490230213940656986257063110054851311198500991351749667721132319554806619166584592671214408254544729933600049259398553237825343772362013 : Int) * 1000000000000000000000) * (((43392181396484375 * 2 ^ 507 : Nat) : Int) : Int) = (2333241308945538478122771701868213087698862812070338935100069324071959096792420338832207626797084639819321586333254303415614781567210325177047645861632126233097525512051 : Int) * 1000000000000000000000 * ((455 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS002G013082P07AtanSeries.hi) = N3.frac (2333241308945538478122771701868213087698862812070338935100069324071959096792420338832207626797084639819321586333254303415614781567210325177047645861632126233097525512051) (((43392181396484375 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS002G013082P07AtanShifted.lo = N3.frac (2333241308926806776589141939238876851736389693444282608329140296301305290887358325472105286565615072075201815443711340936680702016628166519514496643807525957785892698253) (((43392181396484375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_634c738b51f49420
  have hBridge21 : q11EdgeS002G013082P07AtanShifted.hi = N3.frac (2333241308945538478122771701868213087698862812070338935100069324071959096792420338832207626797084639819321586333254303415614781567210325177047645861632126233097525512051) (((43392181396484375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_538d9e45dd02b657
  have hInt22 : (((43392181396484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt23 : (((43392181396484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt24 : (2333241308926806776589141939238876851736389693444282608329140296301305290887358325472105286565615072075201815443711340936680702016628166519514496643807525957785892698253 : Int) * ((43392181396484375 * 2 ^ 507 : Nat) : Int) = (2333241308926806776589141939238876851736389693444282608329140296301305290887358325472105286565615072075201815443711340936680702016628166519514496643807525957785892698253 : Int) * ((43392181396484375 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS002G013082P07AtanSeries.lo) = q11EdgeS002G013082P07AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((43392181396484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt27 : (((43392181396484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt28 : (2333241308945538478122771701868213087698862812070338935100069324071959096792420338832207626797084639819321586333254303415614781567210325177047645861632126233097525512051 : Int) * ((43392181396484375 * 2 ^ 507 : Nat) : Int) = (2333241308945538478122771701868213087698862812070338935100069324071959096792420338832207626797084639819321586333254303415614781567210325177047645861632126233097525512051 : Int) * ((43392181396484375 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS002G013082P07AtanSeries.hi) = q11EdgeS002G013082P07AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS002G013082P07AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_29afaa2d3ab149a1 : q11EdgeS002G013082P07AtanPositive.lo = N3.frac (26225506543677983028413499984558306079719254905550111859328323893593732430522602019280913264365379049178415582717917934602048688410560665253507628535926152037258524899469) (((43392181396484375 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G013082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2f1ab9d3627e919d : q11EdgeS002G013082P07AtanPositive.hi = N3.frac (26225506543696714730038035064972844009459560135507745188922652099278790196340682683305306429631280191780438667328669783281156928195398184769756222805531627180689327638387) (((43392181396484375 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G013082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G013082P07AtanPositive_exact : atanP q11EdgeS002G013082P07AtanMagnitude = q11EdgeS002G013082P07AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G013082P07AtanMagnitude q11EdgeS002G013082P07AtanReduced q11EdgeS002G013082P07AtanShifted q11EdgeS002G013082P07AtanPositive
    q11EdgeS002G013082P07AtanReduced_exact q11EdgeS002G013082P07AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G013082P07AtanMagnitude = N3.frac (12449407216033961603) (1606506383593750000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1606506383593750000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1606506383593749999 rfl
  have hInt7 : (1 : Int) * 1606506383593750000 < (12449407216033961603 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10842900832440211602 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G013082P07AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G013082P07AtanShifted.lo = N3.frac (2333241308926806776589141939238876851736389693444282608329140296301305290887358325472105286565615072075201815443711340936680702016628166519514496643807525957785892698253) (((43392181396484375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_634c738b51f49420
  have hBridge24 : q11EdgeS002G013082P07AtanShifted.hi = N3.frac (2333241308945538478122771701868213087698862812070338935100069324071959096792420338832207626797084639819321586333254303415614781567210325177047645861632126233097525512051) (((43392181396484375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_538d9e45dd02b657
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((43392181396484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt32 : (((43392181396484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt33 : ((157079632679489661923 : Int) * ((43392181396484375 * 2 ^ 507 : Nat) : Int) - (2333241308945538478122771701868213087698862812070338935100069324071959096792420338832207626797084639819321586333254303415614781567210325177047645861632126233097525512051 : Int) * 100000000000000000000) * (((43392181396484375 * 2 ^ 507 : Nat) : Int) : Int) = (26225506543677983028413499984558306079719254905550111859328323893593732430522602019280913264365379049178415582717917934602048688410560665253507628535926152037258524899469 : Int) * 100000000000000000000 * ((43392181396484375 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G013082P07AtanShifted.hi) = N3.frac (26225506543677983028413499984558306079719254905550111859328323893593732430522602019280913264365379049178415582717917934602048688410560665253507628535926152037258524899469) (((43392181396484375 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((43392181396484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt42 : (((43392181396484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt43 : ((314159265358979323847 : Int) * ((43392181396484375 * 2 ^ 507 : Nat) : Int) - (2333241308926806776589141939238876851736389693444282608329140296301305290887358325472105286565615072075201815443711340936680702016628166519514496643807525957785892698253 : Int) * 200000000000000000000) * (((43392181396484375 * 2 ^ 507 : Nat) : Int) : Int) = (26225506543696714730038035064972844009459560135507745188922652099278790196340682683305306429631280191780438667328669783281156928195398184769756222805531627180689327638387 : Int) * 200000000000000000000 * ((43392181396484375 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G013082P07AtanShifted.lo) = N3.frac (26225506543696714730038035064972844009459560135507745188922652099278790196340682683305306429631280191780438667328669783281156928195398184769756222805531627180689327638387) (((43392181396484375 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G013082P07AtanPositive.lo = N3.frac (26225506543677983028413499984558306079719254905550111859328323893593732430522602019280913264365379049178415582717917934602048688410560665253507628535926152037258524899469) (((43392181396484375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_29afaa2d3ab149a1
  have hBridge46 : q11EdgeS002G013082P07AtanPositive.hi = N3.frac (26225506543696714730038035064972844009459560135507745188922652099278790196340682683305306429631280191780438667328669783281156928195398184769756222805531627180689327638387) (((43392181396484375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2f1ab9d3627e919d
  have hInt47 : (((43392181396484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt48 : (((43392181396484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt49 : (26225506543677983028413499984558306079719254905550111859328323893593732430522602019280913264365379049178415582717917934602048688410560665253507628535926152037258524899469 : Int) * ((43392181396484375 * 2 ^ 507 : Nat) : Int) = (26225506543677983028413499984558306079719254905550111859328323893593732430522602019280913264365379049178415582717917934602048688410560665253507628535926152037258524899469 : Int) * ((43392181396484375 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G013082P07AtanShifted.hi) = q11EdgeS002G013082P07AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((43392181396484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt52 : (((43392181396484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 43392181396484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt53 : (26225506543696714730038035064972844009459560135507745188922652099278790196340682683305306429631280191780438667328669783281156928195398184769756222805531627180689327638387 : Int) * ((43392181396484375 * 2 ^ 507 : Nat) : Int) = (26225506543696714730038035064972844009459560135507745188922652099278790196340682683305306429631280191780438667328669783281156928195398184769756222805531627180689327638387 : Int) * ((43392181396484375 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G013082P07AtanShifted.lo) = q11EdgeS002G013082P07AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G013082P07AtanValue_exact : atanI q11EdgeS002G013082P07AtanArgument = q11EdgeS002G013082P07AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G013082P07AtanArgument q11EdgeS002G013082P07AtanMagnitude q11EdgeS002G013082P07AtanPositive q11EdgeS002G013082P07AtanValue
    q11EdgeS002G013082P07AtanMagnitude_exact q11EdgeS002G013082P07AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G013082P07AtanArgument = N3.frac (12449407216033961603) (1606506383593750000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1606506383593750000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1606506383593749999 rfl
  have hInt7 : (0 : Int) * 1606506383593750000 ≤ (12449407216033961603 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12449407216033961603 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G013082P07AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G013082P07AtanPositive.lo = N3.frac (26225506543677983028413499984558306079719254905550111859328323893593732430522602019280913264365379049178415582717917934602048688410560665253507628535926152037258524899469) (((43392181396484375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_29afaa2d3ab149a1
  have hBridge10 : q11EdgeS002G013082P07AtanPositive.hi = N3.frac (26225506543696714730038035064972844009459560135507745188922652099278790196340682683305306429631280191780438667328669783281156928195398184769756222805531627180689327638387) (((43392181396484375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2f1ab9d3627e919d
  have hInt11 : 0 < ((43392181396484375 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 43392181396484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt12 : (1586004542507 : Int) * ((43392181396484375 * 2 ^ 507 : Nat) : Int) ≤ (26225506543677983028413499984558306079719254905550111859328323893593732430522602019280913264365379049178415582717917934602048688410560665253507628535926152037258524899469 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 15066194577004180696718992939863085736446457701704822231594643049060491517687757981208673803357947588164412808045649569776709076970005015861901707046179312747786948050944 rfl
  have hInt13 : (26225506543677983028413499984558306079719254905550111859328323893593732430522602019280913264365379049178415582717917934602048688410560665253507628535926152037258524899469 : Int) * 1099511627776 < ((1586004542507 : Int)+1) * ((43392181396484375 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 3114868980036158058847429326452314828233377881175969751009087083797673489198556990371988940883829651870419238805422601966379933386169957761932277977820687252213051949055 rfl
  have hBridge14 : (rdn q11EdgeS002G013082P07AtanPositive.lo) = N3.frac (1586004542507) 1099511627776 := root129_rdn_cert (1586004542507 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((43392181396484375 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 43392181396484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 43392181396484374)
  have hInt16 : ((1586004542509 : Int)-1) * ((43392181396484375 * 2 ^ 507 : Nat) : Int) < (26225506543696714730038035064972844009459560135507745188922652099278790196340682683305306429631280191780438667328669783281156928195398184769756222805531627180689327638387 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 17480854764170751786956226657203809517570043857634549418958114211430009704332935121747960228964872259225921253562113607954445153602490008683769498297688305433876273037311 rfl
  have hInt17 : (26225506543696714730038035064972844009459560135507745188922652099278790196340682683305306429631280191780438667328669783281156928195398184769756222805531627180689327638387 : Int) * 1099511627776 ≤ (1586004542509 : Int) * ((43392181396484375 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 700208792869586968610195609111591047109791725246242563645615921428155302553379849832702515276904980808910793288958563788643856753684964940064486726311694566123726962688 rfl
  have hBridge18 : (rup q11EdgeS002G013082P07AtanPositive.hi) = N3.frac (1586004542509) 1099511627776 := root129_rup_cert (1586004542509 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G013082P07AtanValue.lo = N3.frac (1586004542507) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G013082P07AtanValue.hi = N3.frac (1586004542509) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1586004542507 : Int) * 1099511627776 = (1586004542507 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G013082P07AtanPositive.lo) = q11EdgeS002G013082P07AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1586004542509 : Int) * 1099511627776 = (1586004542509 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G013082P07AtanPositive.hi) = q11EdgeS002G013082P07AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G013082P07 : EV := ⟨⟨((-395995290561 : Rat) / 549755813888), ((-791990581119 : Rat) / 1099511627776)⟩, ⟨((540772027999 : Rat) / 2199023255552), ((270386014001 : Rat) / 1099511627776)⟩, ⟨((1586004542507 : Rat) / 1099511627776), ((1586004542509 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS002G013082P07AtU_exact : edge q11EdgeS002G013082P07U q11EdgeS002G013082Y = q11EdgeS002G013082P07 := by
  refine q11Edge082_exact q11EdgeS002G013082P07U q11EdgeS002G013082Y q11EdgeS002G013082P07LogArgument q11EdgeS002G013082P07AtanArgument q11EdgeS002G013082P07LogValue q11EdgeS002G013082P07AtanValue q11EdgeS002G013082P07
    q11EdgeS002G013082P07LogArgument_exact q11EdgeS002G013082P07AtanArgument_exact q11EdgeS002G013082P07LogValue_exact q11EdgeS002G013082P07AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G013082P07U = N3.frac (12449407216033961603) (9816020748875500625) := rfl
  have hBridge5 : q11EdgeS002G013082Y = N3.frac (2570410213750000) (15705633198200801) := rfl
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
  have hInt17 : 0 < (9816020748875500625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9816020748875500624 rfl
  have hInt18 : (0 : Int) * 9816020748875500625 ≤ (12449407216033961603 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12449407216033961603 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G013082P07U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (15705633198200801 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15705633198200800 rfl
  have hInt22 : (0 : Int) * 15705633198200801 ≤ (2570410213750000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2570410213750000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G013082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G013082P07LogValue.lo = N3.frac (540772027999) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G013082P07LogValue.hi = N3.frac (270386014001) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (540772027999 : Int) * (2199023255552 : Int) = (540772027999 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G013082P07LogValue.lo) = N3.frac (540772027999) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (270386014001 : Int) * (1099511627776 : Int) = (270386014001 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G013082P07LogValue.hi) = N3.frac (270386014001) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G013082P07AtanValue.lo = N3.frac (1586004542507) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G013082P07AtanValue.hi = N3.frac (1586004542509) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((540772027999 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1658251227553 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G013082P07LogValue.lo) - (1 : Rat)) = N3.frac (-1658251227553) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (9816020748875500625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (21585657903758184427521310720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (12449407216033961603 : Int) * (-1658251227553 : Int) * (21585657903758184427521310720000 : Int) = (-20644244798295493092312417647459 : Int) * 9816020748875500625 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G013082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G013082P07LogValue.lo) - (1 : Rat))) = N3.frac (-20644244798295493092312417647459) (21585657903758184427521310720000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (15705633198200801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1079282895187909221376065536 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (2570410213750000 : Int) * (1586004542507 : Int) * (1079282895187909221376065536 : Int) = (254792642194618051929453125 : Int) * 15705633198200801 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G013082Y * q11EdgeS002G013082P07AtanValue.lo) = N3.frac (254792642194618051929453125) (1079282895187909221376065536) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (21585657903758184427521310720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1079282895187909221376065536 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (21585657903758184427521310720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-20644244798295493092312417647459 : Int) * 1079282895187909221376065536 + (254792642194618051929453125 : Int) * 21585657903758184427521310720000) * (21585657903758184427521310720000 : Int) = (-15548391954403132053723355147459 : Int) * 21585657903758184427521310720000 * 1079282895187909221376065536 := rfl
  have hBridge57 : ((q11EdgeS002G013082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G013082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS002G013082Y * q11EdgeS002G013082P07AtanValue.lo)) = N3.frac (-15548391954403132053723355147459) (21585657903758184427521310720000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((270386014001 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-829125613775 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G013082P07LogValue.hi) - (1 : Rat)) = N3.frac (-829125613775) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (9816020748875500625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (431713158075163688550426214400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (12449407216033961603 : Int) * (-829125613775 : Int) * (431713158075163688550426214400 : Int) = (-412884895965162897413286315253 : Int) * 9816020748875500625 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS002G013082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G013082P07LogValue.hi) - (1 : Rat))) = N3.frac (-412884895965162897413286315253) (431713158075163688550426214400) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (15705633198200801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1079282895187909221376065536 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (2570410213750000 : Int) * (1586004542509 : Int) * (1079282895187909221376065536 : Int) = (254792642194939353206171875 : Int) * 15705633198200801 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS002G013082Y * q11EdgeS002G013082P07AtanValue.hi) = N3.frac (254792642194939353206171875) (1079282895187909221376065536) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (431713158075163688550426214400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1079282895187909221376065536 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (431713158075163688550426214400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-412884895965162897413286315253 : Int) * 1079282895187909221376065536 + (254792642194939353206171875 : Int) * 431713158075163688550426214400) * (431713158075163688550426214400 : Int) = (-310967839087187156130817565253 : Int) * 431713158075163688550426214400 * 1079282895187909221376065536 := rfl
  have hBridge77 : ((q11EdgeS002G013082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G013082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS002G013082Y * q11EdgeS002G013082P07AtanValue.hi)) = N3.frac (-310967839087187156130817565253) (431713158075163688550426214400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (21585657903758184427521310720000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-791990581122 : Int) * 21585657903758184427521310720000 ≤ (-15548391954403132053723355147459 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13087137614205667401134627618816 rfl
  have hInt80 : (-15548391954403132053723355147459 : Int) * 1099511627776 < ((-791990581122 : Int)+1) * 21585657903758184427521310720000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8498520289552517026386683101183 rfl
  have hBridge81 : (rdn ((q11EdgeS002G013082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G013082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS002G013082Y * q11EdgeS002G013082P07AtanValue.lo))) = N3.frac (-791990581122) 1099511627776 := root129_rdn_cert (-791990581122 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (431713158075163688550426214400 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-791990581119 : Int)-1) * 431713158075163688550426214400 < (-310967839087187156130817565253 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 360922311619268797318584860671 rfl
  have hInt84 : (-310967839087187156130817565253 : Int) * 1099511627776 ≤ (-791990581119 : Int) * 431713158075163688550426214400 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 70790846455894891231841353728 rfl
  have hBridge85 : (rup ((q11EdgeS002G013082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G013082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS002G013082Y * q11EdgeS002G013082P07AtanValue.hi))) = N3.frac (-791990581119) 1099511627776 := root129_rup_cert (-791990581119 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G013082P07.g.lo = N3.frac (-395995290561) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-791990581122 : Int) * 549755813888 = (-395995290561 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G013082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G013082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS002G013082Y * q11EdgeS002G013082P07AtanValue.lo))) = q11EdgeS002G013082P07.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G013082P07.g.hi = N3.frac (-791990581119) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-791990581119 : Int) * 1099511627776 = (-791990581119 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G013082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G013082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS002G013082Y * q11EdgeS002G013082P07AtanValue.hi))) = q11EdgeS002G013082P07.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G013082P07.l.lo = N3.frac (540772027999) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (540772027999 : Int) * 2199023255552 = (540772027999 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G013082P07LogValue.lo) = q11EdgeS002G013082P07.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G013082P07.l.hi = N3.frac (270386014001) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (270386014001 : Int) * 1099511627776 = (270386014001 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G013082P07LogValue.hi) = q11EdgeS002G013082P07.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G013082P07.a.lo = N3.frac (1586004542507) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1586004542507 : Int) * 1099511627776 = (1586004542507 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G013082P07AtanValue.lo = q11EdgeS002G013082P07.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G013082P07.a.hi = N3.frac (1586004542509) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1586004542509 : Int) * 1099511627776 = (1586004542509 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS002G013082P07AtanValue.hi = q11EdgeS002G013082P07.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G013082P07_exact : edge (q11EdgeS002G013082X - pinnedEdge 7) q11EdgeS002G013082Y = q11EdgeS002G013082P07 := by
  rw [q11EdgeS002G013082P07U_exact]
  exact q11EdgeS002G013082P07AtU_exact

end Li2Lean.P0.Q11Data
end
