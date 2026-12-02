/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G036.Coordinates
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
def q11EdgeS002G036082P05U : Rat := ((3807927063325039028237 : Rat) / 2520067242172221002500)
def q11EdgeS002G036082P05LogArgument : Rat := ((14763395081291616191441062325739253283328169 : Rat) / 6350738905069503577598960283702105006250000)
def q11EdgeS002G036082P05AtanArgument : Rat := ((3807927063325039028237 : Rat) / 512919644475000000000)
theorem q11EdgeS002G036082P05U_exact : q11EdgeS002G036082X - pinnedEdge 5 = q11EdgeS002G036082P05U := by
  have hBridge1 : q11EdgeS002G036082X = N3.frac (12025971800451464810849) (5040134484344442005000) := rfl
  have hBridge2 : pinnedEdge 5 = N3.frac (28) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5040134484344442005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2520067242172221002500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12025971800451464810849 : Int) * 32 - (28 : Int) * 5040134484344442005000) * (2520067242172221002500 : Int) = (3807927063325039028237 : Int) * 5040134484344442005000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G036082X - pinnedEdge 5) = N3.frac (3807927063325039028237) (2520067242172221002500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G036082P05U = N3.frac (3807927063325039028237) (2520067242172221002500) := rfl
  have hInt9 : (2520067242172221002500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2520067242172221002500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (3807927063325039028237 : Int) * 2520067242172221002500 = (3807927063325039028237 : Int) * 2520067242172221002500 := rfl
  have hBridge12 : (q11EdgeS002G036082X - pinnedEdge 5) = q11EdgeS002G036082P05U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G036082P05LogArgument_exact : q11EdgeS002G036082P05U ^ 2 + q11EdgeS002G036082Y ^ 2 = q11EdgeS002G036082P05LogArgument := by
  have hBridge1 : q11EdgeS002G036082P05U = N3.frac (3807927063325039028237) (2520067242172221002500) := rfl
  have hInt2 : (2520067242172221002500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2520067242172221002500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6350738905069503577598960283702105006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3807927063325039028237 : Int) * (3807927063325039028237 : Int) * (6350738905069503577598960283702105006250000 : Int) = (14500308519603255793415437325739253283328169 : Int) * 2520067242172221002500 * 2520067242172221002500 := rfl
  have hBridge6 : (q11EdgeS002G036082P05U * q11EdgeS002G036082P05U) = N3.frac (14500308519603255793415437325739253283328169) (6350738905069503577598960283702105006250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G036082P05U ^ 2) = (q11EdgeS002G036082P05U * q11EdgeS002G036082P05U) := pow_two q11EdgeS002G036082P05U
  have hBridge8 : (q11EdgeS002G036082P05U ^ 2) = N3.frac (14500308519603255793415437325739253283328169) (6350738905069503577598960283702105006250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G036082Y = N3.frac (205167857790000000) (1008026896868888401) := rfl
  have hInt10 : (1008026896868888401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1008026896868888401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1016118224811120572415833645392336801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (205167857790000000 : Int) * (205167857790000000 : Int) * (1016118224811120572415833645392336801 : Int) = (42093849870137663684100000000000000 : Int) * 1008026896868888401 * 1008026896868888401 := rfl
  have hBridge14 : (q11EdgeS002G036082Y * q11EdgeS002G036082Y) = N3.frac (42093849870137663684100000000000000) (1016118224811120572415833645392336801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G036082Y ^ 2) = (q11EdgeS002G036082Y * q11EdgeS002G036082Y) := pow_two q11EdgeS002G036082Y
  have hBridge16 : (q11EdgeS002G036082Y ^ 2) = N3.frac (42093849870137663684100000000000000) (1016118224811120572415833645392336801) := hBridge15.trans hBridge14
  have hInt17 : (6350738905069503577598960283702105006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1016118224811120572415833645392336801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6350738905069503577598960283702105006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((14500308519603255793415437325739253283328169 : Int) * 1016118224811120572415833645392336801 + (42093849870137663684100000000000000 : Int) * 6350738905069503577598960283702105006250000) * (6350738905069503577598960283702105006250000 : Int) = (14763395081291616191441062325739253283328169 : Int) * 6350738905069503577598960283702105006250000 * 1016118224811120572415833645392336801 := rfl
  have hBridge21 : ((q11EdgeS002G036082P05U ^ 2) + (q11EdgeS002G036082Y ^ 2)) = N3.frac (14763395081291616191441062325739253283328169) (6350738905069503577598960283702105006250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G036082P05LogArgument = N3.frac (14763395081291616191441062325739253283328169) (6350738905069503577598960283702105006250000) := rfl
  have hInt23 : (6350738905069503577598960283702105006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6350738905069503577598960283702105006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14763395081291616191441062325739253283328169 : Int) * 6350738905069503577598960283702105006250000 = (14763395081291616191441062325739253283328169 : Int) * 6350738905069503577598960283702105006250000 := rfl
  have hBridge26 : ((q11EdgeS002G036082P05U ^ 2) + (q11EdgeS002G036082Y ^ 2)) = q11EdgeS002G036082P05LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G036082P05AtanArgument_exact : q11EdgeS002G036082P05U / q11EdgeS002G036082Y = q11EdgeS002G036082P05AtanArgument := by
  have hBridge1 : q11EdgeS002G036082P05U = N3.frac (3807927063325039028237) (2520067242172221002500) := rfl
  have hBridge2 : q11EdgeS002G036082Y = N3.frac (205167857790000000) (1008026896868888401) := rfl
  have hInt3 : (2520067242172221002500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1008026896868888401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (512919644475000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (205167857790000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (3807927063325039028237 : Int) * 1008026896868888401 * (512919644475000000000 : Int) = (3807927063325039028237 : Int) * 2520067242172221002500 * (205167857790000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G036082P05U / q11EdgeS002G036082Y) = N3.frac (3807927063325039028237) (512919644475000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G036082P05AtanArgument = N3.frac (3807927063325039028237) (512919644475000000000) := rfl
  have hInt10 : (512919644475000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (512919644475000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3807927063325039028237 : Int) * 512919644475000000000 = (3807927063325039028237 : Int) * 512919644475000000000 := rfl
  have hBridge13 : (q11EdgeS002G036082P05U / q11EdgeS002G036082Y) = q11EdgeS002G036082P05AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G036082P05LogK : Int := 1
def q11EdgeS002G036082P05LogDown : Rat := ((319500706925 : Rat) / 274877906944)
def q11EdgeS002G036082P05LogUp : Rat := ((1278002827701 : Rat) / 1099511627776)
def q11EdgeS002G036082P05LogY : Rat := ((44622799981 : Rat) / 594378613869)
theorem q11EdgeS002G036082P05LogK_exact : logRed q11EdgeS002G036082P05LogArgument = q11EdgeS002G036082P05LogK := by
  have hBridge1 : q11EdgeS002G036082P05LogArgument = N3.frac (14763395081291616191441062325739253283328169) (6350738905069503577598960283702105006250000) := rfl
  have hInt2 : (6350738905069503577598960283702105006250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (975075488664878368270699150266715686449929 : Int) * 14763395081291616191441062325739253283328169 + (-2266732247762835458480320090767488664284559 : Int) * 6350738905069503577598960283702105006250000 = 1 := rfl
  have hBridge4 : q11EdgeS002G036082P05LogArgument.num = (14763395081291616191441062325739253283328169 : Int) ∧ q11EdgeS002G036082P05LogArgument.den = (6350738905069503577598960283702105006250000 : Nat) := N3.canonical hInt2 (975075488664878368270699150266715686449929) (-2266732247762835458480320090767488664284559) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 143 ≤ 14763395081291616191441062325739253283328169 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (14763395081291616191441062325739253283328169 : Nat) < 2 ^ (143 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 14763395081291616191441062325739253283328169 = 143 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 142 ≤ 6350738905069503577598960283702105006250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (6350738905069503577598960283702105006250000 : Nat) < 2 ^ (142 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 6350738905069503577598960283702105006250000 = 142 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (6350738905069503577598960283702105006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (12701477810139007155197920567404210012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (14763395081291616191441062325739253283328169 : Int) * 1 * (12701477810139007155197920567404210012500000 : Int) = (14763395081291616191441062325739253283328169 : Int) * 6350738905069503577598960283702105006250000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS002G036082P05LogArgument / pow2z (1 : Int)) = N3.frac (14763395081291616191441062325739253283328169) (12701477810139007155197920567404210012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (12701477810139007155197920567404210012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12701477810139007155197920567404210012499999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (14763395081291616191441062325739253283328169 : Int) * 3 ≤ (4 : Int) * 12701477810139007155197920567404210012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6515725996681180046468495292399080200015493 rfl
  have hBridge42 : (q11EdgeS002G036082P05LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (12701477810139007155197920567404210012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12701477810139007155197920567404210012499999 rfl
  have hInt45 : (2 : Int) * 12701477810139007155197920567404210012500000 ≤ (14763395081291616191441062325739253283328169 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18887229623596834263927345842409339824984507 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G036082P05LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (143 : Int) - 142 = 1 := rfl
  have he : (Nat.log2 q11EdgeS002G036082P05LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G036082P05LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 14763395081291616191441062325739253283328169 : Int) - (Nat.log2 6350738905069503577598960283702105006250000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G036082P05LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS002G036082P05LogDown_exact : rdn (q11EdgeS002G036082P05LogArgument / pow2z q11EdgeS002G036082P05LogK) = q11EdgeS002G036082P05LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G036082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS002G036082P05LogK]
  have hBridge8 : pow2z q11EdgeS002G036082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G036082P05LogArgument = N3.frac (14763395081291616191441062325739253283328169) (6350738905069503577598960283702105006250000) := rfl
  have hInt10 : (6350738905069503577598960283702105006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12701477810139007155197920567404210012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14763395081291616191441062325739253283328169 : Int) * 1 * (12701477810139007155197920567404210012500000 : Int) = (14763395081291616191441062325739253283328169 : Int) * 6350738905069503577598960283702105006250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS002G036082P05LogArgument / pow2z q11EdgeS002G036082P05LogK) = N3.frac (14763395081291616191441062325739253283328169) (12701477810139007155197920567404210012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (12701477810139007155197920567404210012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1278002827700 : Int) * 12701477810139007155197920567404210012500000 ≤ (14763395081291616191441062325739253283328169 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4681888779724838637665875231255273733622144 rfl
  have hInt18 : (14763395081291616191441062325739253283328169 : Int) * 1099511627776 < ((1278002827700 : Int)+1) * 12701477810139007155197920567404210012500000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8019589030414168517532045336148936278877855 rfl
  have hBridge19 : (rdn (q11EdgeS002G036082P05LogArgument / pow2z q11EdgeS002G036082P05LogK)) = N3.frac (1278002827700) 1099511627776 := root129_rdn_cert (1278002827700 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G036082P05LogDown = N3.frac (319500706925) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1278002827700 : Int) * 274877906944 = (319500706925 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G036082P05LogArgument / pow2z q11EdgeS002G036082P05LogK)) = q11EdgeS002G036082P05LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G036082P05LogUp_exact : rup (q11EdgeS002G036082P05LogArgument / pow2z q11EdgeS002G036082P05LogK) = q11EdgeS002G036082P05LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G036082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS002G036082P05LogK]
  have hBridge8 : pow2z q11EdgeS002G036082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G036082P05LogArgument = N3.frac (14763395081291616191441062325739253283328169) (6350738905069503577598960283702105006250000) := rfl
  have hInt10 : (6350738905069503577598960283702105006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12701477810139007155197920567404210012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14763395081291616191441062325739253283328169 : Int) * 1 * (12701477810139007155197920567404210012500000 : Int) = (14763395081291616191441062325739253283328169 : Int) * 6350738905069503577598960283702105006250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS002G036082P05LogArgument / pow2z q11EdgeS002G036082P05LogK) = N3.frac (14763395081291616191441062325739253283328169) (12701477810139007155197920567404210012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (12701477810139007155197920567404210012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1278002827701 : Int)-1) * 12701477810139007155197920567404210012500000 < (14763395081291616191441062325739253283328169 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4681888779724838637665875231255273733622143 rfl
  have hInt18 : (14763395081291616191441062325739253283328169 : Int) * 1099511627776 ≤ (1278002827701 : Int) * 12701477810139007155197920567404210012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8019589030414168517532045336148936278877856 rfl
  have hBridge19 : (rup (q11EdgeS002G036082P05LogArgument / pow2z q11EdgeS002G036082P05LogK)) = N3.frac (1278002827701) 1099511627776 := root129_rup_cert (1278002827701 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G036082P05LogUp = N3.frac (1278002827701) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1278002827701 : Int) * 1099511627776 = (1278002827701 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G036082P05LogArgument / pow2z q11EdgeS002G036082P05LogK)) = q11EdgeS002G036082P05LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G036082P05LogY_exact : logCoordinate q11EdgeS002G036082P05LogDown = q11EdgeS002G036082P05LogY := by
  have hBridge1 : q11EdgeS002G036082P05LogDown = N3.frac (319500706925) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((319500706925 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (44622799981 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS002G036082P05LogDown - (1 : Rat)) = N3.frac (44622799981) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((319500706925 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (594378613869 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS002G036082P05LogDown + (1 : Rat)) = N3.frac (594378613869) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (594378613869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (594378613869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (44622799981 : Int) * 274877906944 * (594378613869 : Int) = (44622799981 : Int) * 274877906944 * (594378613869 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G036082P05LogDown - (1 : Rat)) / (q11EdgeS002G036082P05LogDown + (1 : Rat))) = N3.frac (44622799981) (594378613869) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G036082P05LogDown = ((q11EdgeS002G036082P05LogDown - (1 : Rat)) / (q11EdgeS002G036082P05LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G036082P05LogDown = N3.frac (44622799981) (594378613869) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G036082P05LogY = N3.frac (44622799981) (594378613869) := rfl
  have hInt23 : (594378613869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (594378613869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (44622799981 : Int) * 594378613869 = (44622799981 : Int) * 594378613869 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G036082P05LogDown = q11EdgeS002G036082P05LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G036082P05LogH0 : Rat := ((707602156851000984255216061819799190180311480145172479070254477073886753519990811950514758634444511983134697183678324004 : Rat) / 706270754373940949019026625314745839255436175413698092024755996488903120178199066707747622010089832408255741654504097795)
def q11EdgeS002G036082P05LogH1 : Rat := ((668645190313030453830729006865559113894300120660926210981815799522739473614193697000261311013369 : Rat) / 1999147662432862654461672671866808695708340109694306918121512080415633270874905610874099503027595)
def q11EdgeS002G036082P05LogH2 : Rat := ((1136321148357022860526755581936844809847439145947954702242228991427570464 : Rat) / 5658724152826453141667101105048580654112228549333780562204414868227069395)
def q11EdgeS002G036082P05LogH3 : Rat := ((459655578761211513514829075551358386718322208397 : Rat) / 3203481127433409477632207270003195786593193100639)
def q11EdgeS002G036082P05LogH4 : Rat := ((144595038939869288631260 : Rat) / 1295381767624390596880257)
def q11EdgeS002G036082P05LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G036082P05LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G036082P05LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G036082P05LogP1 : Rat := ((1991194278144333600361 : Rat) / 353285936624833799149161)
def q11EdgeS002G036082P05LogP2 : Rat := ((3964854653314733762344756056909168859330321 : Rat) / 124810953016886083544111971558566069607527003921)
def q11EdgeS002G036082P05LogP3 : Rat := ((7894795899354233347695270110630761369456284238122486777303845881 : Rat) / 44093954437608725779224164454924005096978404280522965419774661310860281)
def q11EdgeS002G036082P05LogP4 : Rat := ((15720072421911497653276661825932187286202525715223345535183272553123949014456589963041 : Rat) / 15577773992983345359441605235325782044480572283332261699648146081160778734090173591226749374241)
def q11EdgeS002G036082P05LogP5 : Rat := ((31301718258524710600205068460736226390463058419353943597563652037427414427924433412950187946706403454257801 : Rat) / 5503408475641098304044363314140876669522879288937907210582514258355089248141810909411020431247453239544849934970161801)
def q11EdgeS002G036082P05LogP6 : Rat := ((62327802292460418162472800406829420451861183614673613563836307120728596215647487076843995949438467213177329290429153393400666161 : Rat) / 1944276817945914240516845804443920108293388749916458483199986090111356089850692243057288430377393570930456258540439732353789246913596303398961)
theorem q11EdgeS002G036082P05LogH6_exact : hsum (q11EdgeS002G036082P05LogY ^ 2) 6 0 = q11EdgeS002G036082P05LogH6 := by
  have hBridge1 : q11EdgeS002G036082P05LogY = N3.frac (44622799981) (594378613869) := rfl
  have hInt2 : (594378613869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (594378613869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (353285936624833799149161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (44622799981 : Int) * (44622799981 : Int) * (353285936624833799149161 : Int) = (1991194278144333600361 : Int) * 594378613869 * 594378613869 := rfl
  have hBridge6 : (q11EdgeS002G036082P05LogY * q11EdgeS002G036082P05LogY) = N3.frac (1991194278144333600361) (353285936624833799149161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G036082P05LogY ^ 2) = (q11EdgeS002G036082P05LogY * q11EdgeS002G036082P05LogY) := pow_two q11EdgeS002G036082P05LogY
  have hBridge8 : (q11EdgeS002G036082P05LogY ^ 2) = N3.frac (1991194278144333600361) (353285936624833799149161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G036082P05LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G036082P05LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G036082P05LogH5_exact : hsum (q11EdgeS002G036082P05LogY ^ 2) 5 1 = q11EdgeS002G036082P05LogH5 := by
  have hBridge1 : q11EdgeS002G036082P05LogY = N3.frac (44622799981) (594378613869) := rfl
  have hInt2 : (594378613869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (594378613869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (353285936624833799149161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (44622799981 : Int) * (44622799981 : Int) * (353285936624833799149161 : Int) = (1991194278144333600361 : Int) * 594378613869 * 594378613869 := rfl
  have hBridge6 : (q11EdgeS002G036082P05LogY * q11EdgeS002G036082P05LogY) = N3.frac (1991194278144333600361) (353285936624833799149161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G036082P05LogY ^ 2) = (q11EdgeS002G036082P05LogY * q11EdgeS002G036082P05LogY) := pow_two q11EdgeS002G036082P05LogY
  have hBridge8 : (q11EdgeS002G036082P05LogY ^ 2) = N3.frac (1991194278144333600361) (353285936624833799149161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G036082P05LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G036082P05LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (353285936624833799149161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1991194278144333600361 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 353285936624833799149161 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G036082P05LogY ^ 2) * q11EdgeS002G036082P05LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G036082P05LogY ^ 2) * q11EdgeS002G036082P05LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G036082P05LogY ^ 2) * q11EdgeS002G036082P05LogH6)) = q11EdgeS002G036082P05LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G036082P05LogY ^ 2) 5 0 q11EdgeS002G036082P05LogH6 q11EdgeS002G036082P05LogH5 q11EdgeS002G036082P05LogH6_exact hBridge32
theorem q11EdgeS002G036082P05LogH4_exact : hsum (q11EdgeS002G036082P05LogY ^ 2) 4 2 = q11EdgeS002G036082P05LogH4 := by
  have hBridge1 : q11EdgeS002G036082P05LogY = N3.frac (44622799981) (594378613869) := rfl
  have hInt2 : (594378613869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (594378613869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (353285936624833799149161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (44622799981 : Int) * (44622799981 : Int) * (353285936624833799149161 : Int) = (1991194278144333600361 : Int) * 594378613869 * 594378613869 := rfl
  have hBridge6 : (q11EdgeS002G036082P05LogY * q11EdgeS002G036082P05LogY) = N3.frac (1991194278144333600361) (353285936624833799149161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G036082P05LogY ^ 2) = (q11EdgeS002G036082P05LogY * q11EdgeS002G036082P05LogY) := pow_two q11EdgeS002G036082P05LogY
  have hBridge8 : (q11EdgeS002G036082P05LogY ^ 2) = N3.frac (1991194278144333600361) (353285936624833799149161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G036082P05LogH4 = N3.frac (144595038939869288631260) (1295381767624390596880257) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G036082P05LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (353285936624833799149161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3886145302873171790640771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1991194278144333600361 : Int) * (1 : Int) * (3886145302873171790640771 : Int) = (1991194278144333600361 : Int) * 353285936624833799149161 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G036082P05LogY ^ 2) * q11EdgeS002G036082P05LogH5) = N3.frac (1991194278144333600361) (3886145302873171790640771) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3886145302873171790640771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1295381767624390596880257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3886145302873171790640771 + (1991194278144333600361 : Int) * 9) * (1295381767624390596880257 : Int) = (144595038939869288631260 : Int) * 9 * 3886145302873171790640771 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G036082P05LogY ^ 2) * q11EdgeS002G036082P05LogH5)) = N3.frac (144595038939869288631260) (1295381767624390596880257) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1295381767624390596880257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1295381767624390596880257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (144595038939869288631260 : Int) * 1295381767624390596880257 = (144595038939869288631260 : Int) * 1295381767624390596880257 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G036082P05LogY ^ 2) * q11EdgeS002G036082P05LogH5)) = q11EdgeS002G036082P05LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G036082P05LogY ^ 2) 4 1 q11EdgeS002G036082P05LogH5 q11EdgeS002G036082P05LogH4 q11EdgeS002G036082P05LogH5_exact hBridge32
theorem q11EdgeS002G036082P05LogH3_exact : hsum (q11EdgeS002G036082P05LogY ^ 2) 3 3 = q11EdgeS002G036082P05LogH3 := by
  have hBridge1 : q11EdgeS002G036082P05LogY = N3.frac (44622799981) (594378613869) := rfl
  have hInt2 : (594378613869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (594378613869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (353285936624833799149161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (44622799981 : Int) * (44622799981 : Int) * (353285936624833799149161 : Int) = (1991194278144333600361 : Int) * 594378613869 * 594378613869 := rfl
  have hBridge6 : (q11EdgeS002G036082P05LogY * q11EdgeS002G036082P05LogY) = N3.frac (1991194278144333600361) (353285936624833799149161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G036082P05LogY ^ 2) = (q11EdgeS002G036082P05LogY * q11EdgeS002G036082P05LogY) := pow_two q11EdgeS002G036082P05LogY
  have hBridge8 : (q11EdgeS002G036082P05LogY ^ 2) = N3.frac (1991194278144333600361) (353285936624833799149161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G036082P05LogH3 = N3.frac (459655578761211513514829075551358386718322208397) (3203481127433409477632207270003195786593193100639) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G036082P05LogH4 = N3.frac (144595038939869288631260) (1295381767624390596880257) := rfl
  have hInt19 : (353285936624833799149161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1295381767624390596880257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (457640161061915639661743895714742255227599014377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1991194278144333600361 : Int) * (144595038939869288631260 : Int) * (457640161061915639661743895714742255227599014377 : Int) = (287916814185124836155025690945161641531884860 : Int) * 353285936624833799149161 * 1295381767624390596880257 := rfl
  have hBridge23 : ((q11EdgeS002G036082P05LogY ^ 2) * q11EdgeS002G036082P05LogH4) = N3.frac (287916814185124836155025690945161641531884860) (457640161061915639661743895714742255227599014377) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (457640161061915639661743895714742255227599014377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3203481127433409477632207270003195786593193100639 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 457640161061915639661743895714742255227599014377 + (287916814185124836155025690945161641531884860 : Int) * 7) * (3203481127433409477632207270003195786593193100639 : Int) = (459655578761211513514829075551358386718322208397 : Int) * 7 * 457640161061915639661743895714742255227599014377 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G036082P05LogY ^ 2) * q11EdgeS002G036082P05LogH4)) = N3.frac (459655578761211513514829075551358386718322208397) (3203481127433409477632207270003195786593193100639) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3203481127433409477632207270003195786593193100639 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3203481127433409477632207270003195786593193100639 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (459655578761211513514829075551358386718322208397 : Int) * 3203481127433409477632207270003195786593193100639 = (459655578761211513514829075551358386718322208397 : Int) * 3203481127433409477632207270003195786593193100639 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G036082P05LogY ^ 2) * q11EdgeS002G036082P05LogH4)) = q11EdgeS002G036082P05LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G036082P05LogY ^ 2) 3 2 q11EdgeS002G036082P05LogH4 q11EdgeS002G036082P05LogH3 q11EdgeS002G036082P05LogH4_exact hBridge32
theorem q11EdgeS002G036082P05LogH2_exact : hsum (q11EdgeS002G036082P05LogY ^ 2) 2 4 = q11EdgeS002G036082P05LogH2 := by
  have hBridge1 : q11EdgeS002G036082P05LogY = N3.frac (44622799981) (594378613869) := rfl
  have hInt2 : (594378613869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (594378613869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (353285936624833799149161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (44622799981 : Int) * (44622799981 : Int) * (353285936624833799149161 : Int) = (1991194278144333600361 : Int) * 594378613869 * 594378613869 := rfl
  have hBridge6 : (q11EdgeS002G036082P05LogY * q11EdgeS002G036082P05LogY) = N3.frac (1991194278144333600361) (353285936624833799149161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G036082P05LogY ^ 2) = (q11EdgeS002G036082P05LogY * q11EdgeS002G036082P05LogY) := pow_two q11EdgeS002G036082P05LogY
  have hBridge8 : (q11EdgeS002G036082P05LogY ^ 2) = N3.frac (1991194278144333600361) (353285936624833799149161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G036082P05LogH2 = N3.frac (1136321148357022860526755581936844809847439145947954702242228991427570464) (5658724152826453141667101105048580654112228549333780562204414868227069395) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G036082P05LogH3 = N3.frac (459655578761211513514829075551358386718322208397) (3203481127433409477632207270003195786593193100639) := rfl
  have hInt19 : (353285936624833799149161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3203481127433409477632207270003195786593193100639 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1131744830565290628333420221009716130822445709866756112440882973645413879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1991194278144333600361 : Int) * (459655578761211513514829075551358386718322208397 : Int) * (1131744830565290628333420221009716130822445709866756112440882973645413879 : Int) = (915263558346446438667072185425735804998687216239717960269203556431317 : Int) * 353285936624833799149161 * 3203481127433409477632207270003195786593193100639 := rfl
  have hBridge23 : ((q11EdgeS002G036082P05LogY ^ 2) * q11EdgeS002G036082P05LogH3) = N3.frac (915263558346446438667072185425735804998687216239717960269203556431317) (1131744830565290628333420221009716130822445709866756112440882973645413879) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1131744830565290628333420221009716130822445709866756112440882973645413879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5658724152826453141667101105048580654112228549333780562204414868227069395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1131744830565290628333420221009716130822445709866756112440882973645413879 + (915263558346446438667072185425735804998687216239717960269203556431317 : Int) * 5) * (5658724152826453141667101105048580654112228549333780562204414868227069395 : Int) = (1136321148357022860526755581936844809847439145947954702242228991427570464 : Int) * 5 * 1131744830565290628333420221009716130822445709866756112440882973645413879 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G036082P05LogY ^ 2) * q11EdgeS002G036082P05LogH3)) = N3.frac (1136321148357022860526755581936844809847439145947954702242228991427570464) (5658724152826453141667101105048580654112228549333780562204414868227069395) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5658724152826453141667101105048580654112228549333780562204414868227069395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5658724152826453141667101105048580654112228549333780562204414868227069395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1136321148357022860526755581936844809847439145947954702242228991427570464 : Int) * 5658724152826453141667101105048580654112228549333780562204414868227069395 = (1136321148357022860526755581936844809847439145947954702242228991427570464 : Int) * 5658724152826453141667101105048580654112228549333780562204414868227069395 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G036082P05LogY ^ 2) * q11EdgeS002G036082P05LogH3)) = q11EdgeS002G036082P05LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G036082P05LogY ^ 2) 2 3 q11EdgeS002G036082P05LogH3 q11EdgeS002G036082P05LogH2 q11EdgeS002G036082P05LogH3_exact hBridge32
theorem q11EdgeS002G036082P05LogH1_exact : hsum (q11EdgeS002G036082P05LogY ^ 2) 1 5 = q11EdgeS002G036082P05LogH1 := by
  have hBridge1 : q11EdgeS002G036082P05LogY = N3.frac (44622799981) (594378613869) := rfl
  have hInt2 : (594378613869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (594378613869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (353285936624833799149161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (44622799981 : Int) * (44622799981 : Int) * (353285936624833799149161 : Int) = (1991194278144333600361 : Int) * 594378613869 * 594378613869 := rfl
  have hBridge6 : (q11EdgeS002G036082P05LogY * q11EdgeS002G036082P05LogY) = N3.frac (1991194278144333600361) (353285936624833799149161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G036082P05LogY ^ 2) = (q11EdgeS002G036082P05LogY * q11EdgeS002G036082P05LogY) := pow_two q11EdgeS002G036082P05LogY
  have hBridge8 : (q11EdgeS002G036082P05LogY ^ 2) = N3.frac (1991194278144333600361) (353285936624833799149161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G036082P05LogH1 = N3.frac (668645190313030453830729006865559113894300120660926210981815799522739473614193697000261311013369) (1999147662432862654461672671866808695708340109694306918121512080415633270874905610874099503027595) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G036082P05LogH2 = N3.frac (1136321148357022860526755581936844809847439145947954702242228991427570464) (5658724152826453141667101105048580654112228549333780562204414868227069395) := rfl
  have hInt19 : (353285936624833799149161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5658724152826453141667101105048580654112228549333780562204414868227069395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1999147662432862654461672671866808695708340109694306918121512080415633270874905610874099503027595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1991194278144333600361 : Int) * (1136321148357022860526755581936844809847439145947954702242228991427570464 : Int) * (1999147662432862654461672671866808695708340109694306918121512080415633270874905610874099503027595 : Int) = (2262636168742902343504782909956215324853417429490571607978439384195049989225160042228143337504 : Int) * 353285936624833799149161 * 5658724152826453141667101105048580654112228549333780562204414868227069395 := rfl
  have hBridge23 : ((q11EdgeS002G036082P05LogY ^ 2) * q11EdgeS002G036082P05LogH2) = N3.frac (2262636168742902343504782909956215324853417429490571607978439384195049989225160042228143337504) (1999147662432862654461672671866808695708340109694306918121512080415633270874905610874099503027595) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1999147662432862654461672671866808695708340109694306918121512080415633270874905610874099503027595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1999147662432862654461672671866808695708340109694306918121512080415633270874905610874099503027595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1999147662432862654461672671866808695708340109694306918121512080415633270874905610874099503027595 + (2262636168742902343504782909956215324853417429490571607978439384195049989225160042228143337504 : Int) * 3) * (1999147662432862654461672671866808695708340109694306918121512080415633270874905610874099503027595 : Int) = (668645190313030453830729006865559113894300120660926210981815799522739473614193697000261311013369 : Int) * 3 * 1999147662432862654461672671866808695708340109694306918121512080415633270874905610874099503027595 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G036082P05LogY ^ 2) * q11EdgeS002G036082P05LogH2)) = N3.frac (668645190313030453830729006865559113894300120660926210981815799522739473614193697000261311013369) (1999147662432862654461672671866808695708340109694306918121512080415633270874905610874099503027595) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1999147662432862654461672671866808695708340109694306918121512080415633270874905610874099503027595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1999147662432862654461672671866808695708340109694306918121512080415633270874905610874099503027595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (668645190313030453830729006865559113894300120660926210981815799522739473614193697000261311013369 : Int) * 1999147662432862654461672671866808695708340109694306918121512080415633270874905610874099503027595 = (668645190313030453830729006865559113894300120660926210981815799522739473614193697000261311013369 : Int) * 1999147662432862654461672671866808695708340109694306918121512080415633270874905610874099503027595 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G036082P05LogY ^ 2) * q11EdgeS002G036082P05LogH2)) = q11EdgeS002G036082P05LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G036082P05LogY ^ 2) 1 4 q11EdgeS002G036082P05LogH2 q11EdgeS002G036082P05LogH1 q11EdgeS002G036082P05LogH2_exact hBridge32
theorem q11EdgeS002G036082P05LogH0_exact : hsum (q11EdgeS002G036082P05LogY ^ 2) 0 6 = q11EdgeS002G036082P05LogH0 := by
  have hBridge1 : q11EdgeS002G036082P05LogY = N3.frac (44622799981) (594378613869) := rfl
  have hInt2 : (594378613869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (594378613869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (353285936624833799149161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (44622799981 : Int) * (44622799981 : Int) * (353285936624833799149161 : Int) = (1991194278144333600361 : Int) * 594378613869 * 594378613869 := rfl
  have hBridge6 : (q11EdgeS002G036082P05LogY * q11EdgeS002G036082P05LogY) = N3.frac (1991194278144333600361) (353285936624833799149161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G036082P05LogY ^ 2) = (q11EdgeS002G036082P05LogY * q11EdgeS002G036082P05LogY) := pow_two q11EdgeS002G036082P05LogY
  have hBridge8 : (q11EdgeS002G036082P05LogY ^ 2) = N3.frac (1991194278144333600361) (353285936624833799149161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G036082P05LogH0 = N3.frac (707602156851000984255216061819799190180311480145172479070254477073886753519990811950514758634444511983134697183678324004) (706270754373940949019026625314745839255436175413698092024755996488903120178199066707747622010089832408255741654504097795) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G036082P05LogH1 = N3.frac (668645190313030453830729006865559113894300120660926210981815799522739473614193697000261311013369) (1999147662432862654461672671866808695708340109694306918121512080415633270874905610874099503027595) := rfl
  have hInt19 : (353285936624833799149161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1999147662432862654461672671866808695708340109694306918121512080415633270874905610874099503027595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (706270754373940949019026625314745839255436175413698092024755996488903120178199066707747622010089832408255741654504097795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1991194278144333600361 : Int) * (668645190313030453830729006865559113894300120660926210981815799522739473614193697000261311013369 : Int) * (706270754373940949019026625314745839255436175413698092024755996488903120178199066707747622010089832408255741654504097795 : Int) = (1331402477060035236189436505053350924875304731474387045498480584983633341791745242767136624354679574878955529174226209 : Int) * 353285936624833799149161 * 1999147662432862654461672671866808695708340109694306918121512080415633270874905610874099503027595 := rfl
  have hBridge23 : ((q11EdgeS002G036082P05LogY ^ 2) * q11EdgeS002G036082P05LogH1) = N3.frac (1331402477060035236189436505053350924875304731474387045498480584983633341791745242767136624354679574878955529174226209) (706270754373940949019026625314745839255436175413698092024755996488903120178199066707747622010089832408255741654504097795) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (706270754373940949019026625314745839255436175413698092024755996488903120178199066707747622010089832408255741654504097795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (706270754373940949019026625314745839255436175413698092024755996488903120178199066707747622010089832408255741654504097795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 706270754373940949019026625314745839255436175413698092024755996488903120178199066707747622010089832408255741654504097795 + (1331402477060035236189436505053350924875304731474387045498480584983633341791745242767136624354679574878955529174226209 : Int) * 1) * (706270754373940949019026625314745839255436175413698092024755996488903120178199066707747622010089832408255741654504097795 : Int) = (707602156851000984255216061819799190180311480145172479070254477073886753519990811950514758634444511983134697183678324004 : Int) * 1 * 706270754373940949019026625314745839255436175413698092024755996488903120178199066707747622010089832408255741654504097795 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G036082P05LogY ^ 2) * q11EdgeS002G036082P05LogH1)) = N3.frac (707602156851000984255216061819799190180311480145172479070254477073886753519990811950514758634444511983134697183678324004) (706270754373940949019026625314745839255436175413698092024755996488903120178199066707747622010089832408255741654504097795) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (706270754373940949019026625314745839255436175413698092024755996488903120178199066707747622010089832408255741654504097795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (706270754373940949019026625314745839255436175413698092024755996488903120178199066707747622010089832408255741654504097795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (707602156851000984255216061819799190180311480145172479070254477073886753519990811950514758634444511983134697183678324004 : Int) * 706270754373940949019026625314745839255436175413698092024755996488903120178199066707747622010089832408255741654504097795 = (707602156851000984255216061819799190180311480145172479070254477073886753519990811950514758634444511983134697183678324004 : Int) * 706270754373940949019026625314745839255436175413698092024755996488903120178199066707747622010089832408255741654504097795 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G036082P05LogY ^ 2) * q11EdgeS002G036082P05LogH1)) = q11EdgeS002G036082P05LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G036082P05LogY ^ 2) 0 5 q11EdgeS002G036082P05LogH1 q11EdgeS002G036082P05LogH0 q11EdgeS002G036082P05LogH1_exact hBridge32
theorem q11EdgeS002G036082P05LogP0_exact : (q11EdgeS002G036082P05LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G036082P05LogP0 := by
  have hBridge1 : q11EdgeS002G036082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G036082P05LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G036082P05LogP1_exact : (q11EdgeS002G036082P05LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G036082P05LogP1 := by
  have hBridge1 : q11EdgeS002G036082P05LogP1 = N3.frac (1991194278144333600361) (353285936624833799149161) := rfl
  have hBridge2 : q11EdgeS002G036082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G036082P05LogY = N3.frac (44622799981) (594378613869) := rfl
  have hInt4 : (594378613869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (594378613869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (353285936624833799149161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (44622799981 : Int) * (44622799981 : Int) * (353285936624833799149161 : Int) = (1991194278144333600361 : Int) * 594378613869 * 594378613869 := rfl
  have hBridge8 : (q11EdgeS002G036082P05LogY * q11EdgeS002G036082P05LogY) = N3.frac (1991194278144333600361) (353285936624833799149161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G036082P05LogY ^ 2) = (q11EdgeS002G036082P05LogY * q11EdgeS002G036082P05LogY) := pow_two q11EdgeS002G036082P05LogY
  have hBridge10 : (q11EdgeS002G036082P05LogY ^ 2) = N3.frac (1991194278144333600361) (353285936624833799149161) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (353285936624833799149161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (353285936624833799149161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (1991194278144333600361 : Int) * (353285936624833799149161 : Int) = (1991194278144333600361 : Int) * 1 * 353285936624833799149161 := rfl
  have hBridge15 : (q11EdgeS002G036082P05LogP0 * (q11EdgeS002G036082P05LogY ^ 2)) = N3.frac (1991194278144333600361) (353285936624833799149161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (353285936624833799149161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (353285936624833799149161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1991194278144333600361 : Int) * 353285936624833799149161 = (1991194278144333600361 : Int) * 353285936624833799149161 := rfl
  have hBridge19 : (q11EdgeS002G036082P05LogP0 * (q11EdgeS002G036082P05LogY ^ 2)) = q11EdgeS002G036082P05LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G036082P05LogY ^ 2) 0 q11EdgeS002G036082P05LogP0 q11EdgeS002G036082P05LogP1 q11EdgeS002G036082P05LogP0_exact hBridge19
theorem q11EdgeS002G036082P05LogP2_exact : (q11EdgeS002G036082P05LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G036082P05LogP2 := by
  have hBridge1 : q11EdgeS002G036082P05LogP2 = N3.frac (3964854653314733762344756056909168859330321) (124810953016886083544111971558566069607527003921) := rfl
  have hBridge2 : q11EdgeS002G036082P05LogP1 = N3.frac (1991194278144333600361) (353285936624833799149161) := rfl
  have hBridge3 : q11EdgeS002G036082P05LogY = N3.frac (44622799981) (594378613869) := rfl
  have hInt4 : (594378613869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (594378613869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (353285936624833799149161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (44622799981 : Int) * (44622799981 : Int) * (353285936624833799149161 : Int) = (1991194278144333600361 : Int) * 594378613869 * 594378613869 := rfl
  have hBridge8 : (q11EdgeS002G036082P05LogY * q11EdgeS002G036082P05LogY) = N3.frac (1991194278144333600361) (353285936624833799149161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G036082P05LogY ^ 2) = (q11EdgeS002G036082P05LogY * q11EdgeS002G036082P05LogY) := pow_two q11EdgeS002G036082P05LogY
  have hBridge10 : (q11EdgeS002G036082P05LogY ^ 2) = N3.frac (1991194278144333600361) (353285936624833799149161) := hBridge9.trans hBridge8
  have hInt11 : (353285936624833799149161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (353285936624833799149161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (124810953016886083544111971558566069607527003921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1991194278144333600361 : Int) * (1991194278144333600361 : Int) * (124810953016886083544111971558566069607527003921 : Int) = (3964854653314733762344756056909168859330321 : Int) * 353285936624833799149161 * 353285936624833799149161 := rfl
  have hBridge15 : (q11EdgeS002G036082P05LogP1 * (q11EdgeS002G036082P05LogY ^ 2)) = N3.frac (3964854653314733762344756056909168859330321) (124810953016886083544111971558566069607527003921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (124810953016886083544111971558566069607527003921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (124810953016886083544111971558566069607527003921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3964854653314733762344756056909168859330321 : Int) * 124810953016886083544111971558566069607527003921 = (3964854653314733762344756056909168859330321 : Int) * 124810953016886083544111971558566069607527003921 := rfl
  have hBridge19 : (q11EdgeS002G036082P05LogP1 * (q11EdgeS002G036082P05LogY ^ 2)) = q11EdgeS002G036082P05LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G036082P05LogY ^ 2) 1 q11EdgeS002G036082P05LogP1 q11EdgeS002G036082P05LogP2 q11EdgeS002G036082P05LogP1_exact hBridge19
theorem q11EdgeS002G036082P05LogP3_exact : (q11EdgeS002G036082P05LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G036082P05LogP3 := by
  have hBridge1 : q11EdgeS002G036082P05LogP3 = N3.frac (7894795899354233347695270110630761369456284238122486777303845881) (44093954437608725779224164454924005096978404280522965419774661310860281) := rfl
  have hBridge2 : q11EdgeS002G036082P05LogP2 = N3.frac (3964854653314733762344756056909168859330321) (124810953016886083544111971558566069607527003921) := rfl
  have hBridge3 : q11EdgeS002G036082P05LogY = N3.frac (44622799981) (594378613869) := rfl
  have hInt4 : (594378613869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (594378613869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (353285936624833799149161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (44622799981 : Int) * (44622799981 : Int) * (353285936624833799149161 : Int) = (1991194278144333600361 : Int) * 594378613869 * 594378613869 := rfl
  have hBridge8 : (q11EdgeS002G036082P05LogY * q11EdgeS002G036082P05LogY) = N3.frac (1991194278144333600361) (353285936624833799149161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G036082P05LogY ^ 2) = (q11EdgeS002G036082P05LogY * q11EdgeS002G036082P05LogY) := pow_two q11EdgeS002G036082P05LogY
  have hBridge10 : (q11EdgeS002G036082P05LogY ^ 2) = N3.frac (1991194278144333600361) (353285936624833799149161) := hBridge9.trans hBridge8
  have hInt11 : (124810953016886083544111971558566069607527003921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (353285936624833799149161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (44093954437608725779224164454924005096978404280522965419774661310860281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3964854653314733762344756056909168859330321 : Int) * (1991194278144333600361 : Int) * (44093954437608725779224164454924005096978404280522965419774661310860281 : Int) = (7894795899354233347695270110630761369456284238122486777303845881 : Int) * 124810953016886083544111971558566069607527003921 * 353285936624833799149161 := rfl
  have hBridge15 : (q11EdgeS002G036082P05LogP2 * (q11EdgeS002G036082P05LogY ^ 2)) = N3.frac (7894795899354233347695270110630761369456284238122486777303845881) (44093954437608725779224164454924005096978404280522965419774661310860281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (44093954437608725779224164454924005096978404280522965419774661310860281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (44093954437608725779224164454924005096978404280522965419774661310860281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7894795899354233347695270110630761369456284238122486777303845881 : Int) * 44093954437608725779224164454924005096978404280522965419774661310860281 = (7894795899354233347695270110630761369456284238122486777303845881 : Int) * 44093954437608725779224164454924005096978404280522965419774661310860281 := rfl
  have hBridge19 : (q11EdgeS002G036082P05LogP2 * (q11EdgeS002G036082P05LogY ^ 2)) = q11EdgeS002G036082P05LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G036082P05LogY ^ 2) 2 q11EdgeS002G036082P05LogP2 q11EdgeS002G036082P05LogP3 q11EdgeS002G036082P05LogP2_exact hBridge19
theorem q11EdgeS002G036082P05LogP4_exact : (q11EdgeS002G036082P05LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G036082P05LogP4 := by
  have hBridge1 : q11EdgeS002G036082P05LogP4 = N3.frac (15720072421911497653276661825932187286202525715223345535183272553123949014456589963041) (15577773992983345359441605235325782044480572283332261699648146081160778734090173591226749374241) := rfl
  have hBridge2 : q11EdgeS002G036082P05LogP3 = N3.frac (7894795899354233347695270110630761369456284238122486777303845881) (44093954437608725779224164454924005096978404280522965419774661310860281) := rfl
  have hBridge3 : q11EdgeS002G036082P05LogY = N3.frac (44622799981) (594378613869) := rfl
  have hInt4 : (594378613869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (594378613869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (353285936624833799149161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (44622799981 : Int) * (44622799981 : Int) * (353285936624833799149161 : Int) = (1991194278144333600361 : Int) * 594378613869 * 594378613869 := rfl
  have hBridge8 : (q11EdgeS002G036082P05LogY * q11EdgeS002G036082P05LogY) = N3.frac (1991194278144333600361) (353285936624833799149161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G036082P05LogY ^ 2) = (q11EdgeS002G036082P05LogY * q11EdgeS002G036082P05LogY) := pow_two q11EdgeS002G036082P05LogY
  have hBridge10 : (q11EdgeS002G036082P05LogY ^ 2) = N3.frac (1991194278144333600361) (353285936624833799149161) := hBridge9.trans hBridge8
  have hInt11 : (44093954437608725779224164454924005096978404280522965419774661310860281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (353285936624833799149161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (15577773992983345359441605235325782044480572283332261699648146081160778734090173591226749374241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7894795899354233347695270110630761369456284238122486777303845881 : Int) * (1991194278144333600361 : Int) * (15577773992983345359441605235325782044480572283332261699648146081160778734090173591226749374241 : Int) = (15720072421911497653276661825932187286202525715223345535183272553123949014456589963041 : Int) * 44093954437608725779224164454924005096978404280522965419774661310860281 * 353285936624833799149161 := rfl
  have hBridge15 : (q11EdgeS002G036082P05LogP3 * (q11EdgeS002G036082P05LogY ^ 2)) = N3.frac (15720072421911497653276661825932187286202525715223345535183272553123949014456589963041) (15577773992983345359441605235325782044480572283332261699648146081160778734090173591226749374241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (15577773992983345359441605235325782044480572283332261699648146081160778734090173591226749374241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (15577773992983345359441605235325782044480572283332261699648146081160778734090173591226749374241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (15720072421911497653276661825932187286202525715223345535183272553123949014456589963041 : Int) * 15577773992983345359441605235325782044480572283332261699648146081160778734090173591226749374241 = (15720072421911497653276661825932187286202525715223345535183272553123949014456589963041 : Int) * 15577773992983345359441605235325782044480572283332261699648146081160778734090173591226749374241 := rfl
  have hBridge19 : (q11EdgeS002G036082P05LogP3 * (q11EdgeS002G036082P05LogY ^ 2)) = q11EdgeS002G036082P05LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G036082P05LogY ^ 2) 3 q11EdgeS002G036082P05LogP3 q11EdgeS002G036082P05LogP4 q11EdgeS002G036082P05LogP3_exact hBridge19
theorem q11EdgeS002G036082P05LogP5_exact : (q11EdgeS002G036082P05LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G036082P05LogP5 := by
  have hBridge1 : q11EdgeS002G036082P05LogP5 = N3.frac (31301718258524710600205068460736226390463058419353943597563652037427414427924433412950187946706403454257801) (5503408475641098304044363314140876669522879288937907210582514258355089248141810909411020431247453239544849934970161801) := rfl
  have hBridge2 : q11EdgeS002G036082P05LogP4 = N3.frac (15720072421911497653276661825932187286202525715223345535183272553123949014456589963041) (15577773992983345359441605235325782044480572283332261699648146081160778734090173591226749374241) := rfl
  have hBridge3 : q11EdgeS002G036082P05LogY = N3.frac (44622799981) (594378613869) := rfl
  have hInt4 : (594378613869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (594378613869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (353285936624833799149161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (44622799981 : Int) * (44622799981 : Int) * (353285936624833799149161 : Int) = (1991194278144333600361 : Int) * 594378613869 * 594378613869 := rfl
  have hBridge8 : (q11EdgeS002G036082P05LogY * q11EdgeS002G036082P05LogY) = N3.frac (1991194278144333600361) (353285936624833799149161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G036082P05LogY ^ 2) = (q11EdgeS002G036082P05LogY * q11EdgeS002G036082P05LogY) := pow_two q11EdgeS002G036082P05LogY
  have hBridge10 : (q11EdgeS002G036082P05LogY ^ 2) = N3.frac (1991194278144333600361) (353285936624833799149161) := hBridge9.trans hBridge8
  have hInt11 : (15577773992983345359441605235325782044480572283332261699648146081160778734090173591226749374241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (353285936624833799149161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5503408475641098304044363314140876669522879288937907210582514258355089248141810909411020431247453239544849934970161801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (15720072421911497653276661825932187286202525715223345535183272553123949014456589963041 : Int) * (1991194278144333600361 : Int) * (5503408475641098304044363314140876669522879288937907210582514258355089248141810909411020431247453239544849934970161801 : Int) = (31301718258524710600205068460736226390463058419353943597563652037427414427924433412950187946706403454257801 : Int) * 15577773992983345359441605235325782044480572283332261699648146081160778734090173591226749374241 * 353285936624833799149161 := rfl
  have hBridge15 : (q11EdgeS002G036082P05LogP4 * (q11EdgeS002G036082P05LogY ^ 2)) = N3.frac (31301718258524710600205068460736226390463058419353943597563652037427414427924433412950187946706403454257801) (5503408475641098304044363314140876669522879288937907210582514258355089248141810909411020431247453239544849934970161801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5503408475641098304044363314140876669522879288937907210582514258355089248141810909411020431247453239544849934970161801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5503408475641098304044363314140876669522879288937907210582514258355089248141810909411020431247453239544849934970161801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (31301718258524710600205068460736226390463058419353943597563652037427414427924433412950187946706403454257801 : Int) * 5503408475641098304044363314140876669522879288937907210582514258355089248141810909411020431247453239544849934970161801 = (31301718258524710600205068460736226390463058419353943597563652037427414427924433412950187946706403454257801 : Int) * 5503408475641098304044363314140876669522879288937907210582514258355089248141810909411020431247453239544849934970161801 := rfl
  have hBridge19 : (q11EdgeS002G036082P05LogP4 * (q11EdgeS002G036082P05LogY ^ 2)) = q11EdgeS002G036082P05LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G036082P05LogY ^ 2) 4 q11EdgeS002G036082P05LogP4 q11EdgeS002G036082P05LogP5 q11EdgeS002G036082P05LogP4_exact hBridge19
theorem q11EdgeS002G036082P05LogP6_exact : (q11EdgeS002G036082P05LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G036082P05LogP6 := by
  have hBridge1 : q11EdgeS002G036082P05LogP6 = N3.frac (62327802292460418162472800406829420451861183614673613563836307120728596215647487076843995949438467213177329290429153393400666161) (1944276817945914240516845804443920108293388749916458483199986090111356089850692243057288430377393570930456258540439732353789246913596303398961) := rfl
  have hBridge2 : q11EdgeS002G036082P05LogP5 = N3.frac (31301718258524710600205068460736226390463058419353943597563652037427414427924433412950187946706403454257801) (5503408475641098304044363314140876669522879288937907210582514258355089248141810909411020431247453239544849934970161801) := rfl
  have hBridge3 : q11EdgeS002G036082P05LogY = N3.frac (44622799981) (594378613869) := rfl
  have hInt4 : (594378613869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (594378613869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (353285936624833799149161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (44622799981 : Int) * (44622799981 : Int) * (353285936624833799149161 : Int) = (1991194278144333600361 : Int) * 594378613869 * 594378613869 := rfl
  have hBridge8 : (q11EdgeS002G036082P05LogY * q11EdgeS002G036082P05LogY) = N3.frac (1991194278144333600361) (353285936624833799149161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G036082P05LogY ^ 2) = (q11EdgeS002G036082P05LogY * q11EdgeS002G036082P05LogY) := pow_two q11EdgeS002G036082P05LogY
  have hBridge10 : (q11EdgeS002G036082P05LogY ^ 2) = N3.frac (1991194278144333600361) (353285936624833799149161) := hBridge9.trans hBridge8
  have hInt11 : (5503408475641098304044363314140876669522879288937907210582514258355089248141810909411020431247453239544849934970161801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (353285936624833799149161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1944276817945914240516845804443920108293388749916458483199986090111356089850692243057288430377393570930456258540439732353789246913596303398961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (31301718258524710600205068460736226390463058419353943597563652037427414427924433412950187946706403454257801 : Int) * (1991194278144333600361 : Int) * (1944276817945914240516845804443920108293388749916458483199986090111356089850692243057288430377393570930456258540439732353789246913596303398961 : Int) = (62327802292460418162472800406829420451861183614673613563836307120728596215647487076843995949438467213177329290429153393400666161 : Int) * 5503408475641098304044363314140876669522879288937907210582514258355089248141810909411020431247453239544849934970161801 * 353285936624833799149161 := rfl
  have hBridge15 : (q11EdgeS002G036082P05LogP5 * (q11EdgeS002G036082P05LogY ^ 2)) = N3.frac (62327802292460418162472800406829420451861183614673613563836307120728596215647487076843995949438467213177329290429153393400666161) (1944276817945914240516845804443920108293388749916458483199986090111356089850692243057288430377393570930456258540439732353789246913596303398961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1944276817945914240516845804443920108293388749916458483199986090111356089850692243057288430377393570930456258540439732353789246913596303398961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1944276817945914240516845804443920108293388749916458483199986090111356089850692243057288430377393570930456258540439732353789246913596303398961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (62327802292460418162472800406829420451861183614673613563836307120728596215647487076843995949438467213177329290429153393400666161 : Int) * 1944276817945914240516845804443920108293388749916458483199986090111356089850692243057288430377393570930456258540439732353789246913596303398961 = (62327802292460418162472800406829420451861183614673613563836307120728596215647487076843995949438467213177329290429153393400666161 : Int) * 1944276817945914240516845804443920108293388749916458483199986090111356089850692243057288430377393570930456258540439732353789246913596303398961 := rfl
  have hBridge19 : (q11EdgeS002G036082P05LogP5 * (q11EdgeS002G036082P05LogY ^ 2)) = q11EdgeS002G036082P05LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G036082P05LogY ^ 2) 5 q11EdgeS002G036082P05LogP5 q11EdgeS002G036082P05LogP6 q11EdgeS002G036082P05LogP5_exact hBridge19
def q11EdgeS002G036082P05LogPositive : QI := ⟨((927525626039 : Rat) / 1099511627776), ((927525626041 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G036082P05LogPositive_exact : logPos q11EdgeS002G036082P05LogArgument q11EdgeS002G036082P05LogK = q11EdgeS002G036082P05LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G036082P05LogArgument q11EdgeS002G036082P05LogK q11EdgeS002G036082P05LogDown q11EdgeS002G036082P05LogUp q11EdgeS002G036082P05LogY q11EdgeS002G036082P05LogH0 q11EdgeS002G036082P05LogP6 q11EdgeS002G036082P05LogPositive
    q11EdgeS002G036082P05LogDown_exact q11EdgeS002G036082P05LogUp_exact q11EdgeS002G036082P05LogY_exact q11EdgeS002G036082P05LogH0_exact q11EdgeS002G036082P05LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G036082P05LogDown = N3.frac (319500706925) (274877906944) := rfl
  have hBridge5 : q11EdgeS002G036082P05LogUp = N3.frac (1278002827701) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G036082P05LogY = N3.frac (44622799981) (594378613869) := rfl
  have hBridge7 : q11EdgeS002G036082P05LogH0 = N3.frac (707602156851000984255216061819799190180311480145172479070254477073886753519990811950514758634444511983134697183678324004) (706270754373940949019026625314745839255436175413698092024755996488903120178199066707747622010089832408255741654504097795) := rfl
  have hBridge8 : q11EdgeS002G036082P05LogP6 = N3.frac (62327802292460418162472800406829420451861183614673613563836307120728596215647487076843995949438467213177329290429153393400666161) (1944276817945914240516845804443920108293388749916458483199986090111356089850692243057288430377393570930456258540439732353789246913596303398961) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (319500706925 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 319500706924 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G036082P05LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (594378613869 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 594378613868 rfl
  have hInt15 : (0 : Int) * 594378613869 ≤ (44622799981 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 44622799981 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS002G036082P05LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (594378613869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (706270754373940949019026625314745839255436175413698092024755996488903120178199066707747622010089832408255741654504097795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (419792232000995990172787440862183457782681240965392609572924472826020067411747085542500496893438150118989561836664710347972519318855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (44622799981 : Int) * (707602156851000984255216061819799190180311480145172479070254477073886753519990811950514758634444511983134697183678324004 : Int) * (419792232000995990172787440862183457782681240965392609572924472826020067411747085542500496893438150118989561836664710347972519318855 : Int) = (31575189511286405740054636582523430129001818502796084376297874377237798760567997686625604544533310155266577237808281869875803043924 : Int) * 594378613869 * 706270754373940949019026625314745839255436175413698092024755996488903120178199066707747622010089832408255741654504097795 := rfl
  have hBridge21 : (q11EdgeS002G036082P05LogY * q11EdgeS002G036082P05LogH0) = N3.frac (31575189511286405740054636582523430129001818502796084376297874377237798760567997686625604544533310155266577237808281869875803043924) (419792232000995990172787440862183457782681240965392609572924472826020067411747085542500496893438150118989561836664710347972519318855) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (419792232000995990172787440862183457782681240965392609572924472826020067411747085542500496893438150118989561836664710347972519318855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (419792232000995990172787440862183457782681240965392609572924472826020067411747085542500496893438150118989561836664710347972519318855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (31575189511286405740054636582523430129001818502796084376297874377237798760567997686625604544533310155266577237808281869875803043924 : Int) * (419792232000995990172787440862183457782681240965392609572924472826020067411747085542500496893438150118989561836664710347972519318855 : Int) = (63150379022572811480109273165046860258003637005592168752595748754475597521135995373251209089066620310533154475616563739751606087848 : Int) * 1 * 419792232000995990172787440862183457782681240965392609572924472826020067411747085542500496893438150118989561836664710347972519318855 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS002G036082P05LogY * q11EdgeS002G036082P05LogH0)) = N3.frac (63150379022572811480109273165046860258003637005592168752595748754475597521135995373251209089066620310533154475616563739751606087848) (419792232000995990172787440862183457782681240965392609572924472826020067411747085542500496893438150118989561836664710347972519318855) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (594378613869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1944276817945914240516845804443920108293388749916458483199986090111356089850692243057288430377393570930456258540439732353789246913596303398961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1155636560028322570090350687389385474312000776352103282793893955760468760541326274598501536005445903242716723547002461198178605290260757224116812474790109 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (44622799981 : Int) * (62327802292460418162472800406829420451861183614673613563836307120728596215647487076843995949438467213177329290429153393400666161 : Int) * (1155636560028322570090350687389385474312000776352103282793893955760468760541326274598501536005445903242716723547002461198178605290260757224116812474790109 : Int) = (2781241054951774504023643332906884655209552235615495234657556107673958167917751358235292007992566911720838452410592769524885331494458142941 : Int) * 594378613869 * 1944276817945914240516845804443920108293388749916458483199986090111356089850692243057288430377393570930456258540439732353789246913596303398961 := rfl
  have hBridge31 : (q11EdgeS002G036082P05LogY * q11EdgeS002G036082P05LogP6) = N3.frac (2781241054951774504023643332906884655209552235615495234657556107673958167917751358235292007992566911720838452410592769524885331494458142941) (1155636560028322570090350687389385474312000776352103282793893955760468760541326274598501536005445903242716723547002461198178605290260757224116812474790109) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (594378613869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (594378613869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (353285936624833799149161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (44622799981 : Int) * (44622799981 : Int) * (353285936624833799149161 : Int) = (1991194278144333600361 : Int) * 594378613869 * 594378613869 := rfl
  have hBridge36 : (q11EdgeS002G036082P05LogY * q11EdgeS002G036082P05LogY) = N3.frac (1991194278144333600361) (353285936624833799149161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS002G036082P05LogY ^ 2) = (q11EdgeS002G036082P05LogY * q11EdgeS002G036082P05LogY) := pow_two q11EdgeS002G036082P05LogY
  have hBridge38 : (q11EdgeS002G036082P05LogY ^ 2) = N3.frac (1991194278144333600361) (353285936624833799149161) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (353285936624833799149161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (353285936624833799149161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 353285936624833799149161 - (1991194278144333600361 : Int) * 1) * (353285936624833799149161 : Int) = (351294742346689465548800 : Int) * 1 * 353285936624833799149161 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS002G036082P05LogY ^ 2)) = N3.frac (351294742346689465548800) (353285936624833799149161) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (1155636560028322570090350687389385474312000776352103282793893955760468760541326274598501536005445903242716723547002461198178605290260757224116812474790109 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (353285936624833799149161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1149123147895570711673353680629739196336287022354843285991616196648061755101141710042080417314215758558069203090118518555077249985096097844675243881267200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (351294742346689465548800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (2781241054951774504023643332906884655209552235615495234657556107673958167917751358235292007992566911720838452410592769524885331494458142941 : Int) * 353285936624833799149161 * (1149123147895570711673353680629739196336287022354843285991616196648061755101141710042080417314215758558069203090118518555077249985096097844675243881267200 : Int) = (2781241054951774504023643332906884655209552235615495234657556107673958167917751358235292007992566911720838452410592769524885331494458142941 : Int) * 1155636560028322570090350687389385474312000776352103282793893955760468760541326274598501536005445903242716723547002461198178605290260757224116812474790109 * (351294742346689465548800 : Int) := rfl
  have hBridge49 : ((q11EdgeS002G036082P05LogY * q11EdgeS002G036082P05LogP6) / ((1 : Rat) - (q11EdgeS002G036082P05LogY ^ 2))) = N3.frac (2781241054951774504023643332906884655209552235615495234657556107673958167917751358235292007992566911720838452410592769524885331494458142941) (1149123147895570711673353680629739196336287022354843285991616196648061755101141710042080417314215758558069203090118518555077249985096097844675243881267200) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (1149123147895570711673353680629739196336287022354843285991616196648061755101141710042080417314215758558069203090118518555077249985096097844675243881267200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (574561573947785355836676840314869598168143511177421642995808098324030877550570855021040208657107879279034601545059259277538624992548048922337621940633600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (2781241054951774504023643332906884655209552235615495234657556107673958167917751358235292007992566911720838452410592769524885331494458142941 : Int) * (574561573947785355836676840314869598168143511177421642995808098324030877550570855021040208657107879279034601545059259277538624992548048922337621940633600 : Int) = (2781241054951774504023643332906884655209552235615495234657556107673958167917751358235292007992566911720838452410592769524885331494458142941 : Int) * 1 * 1149123147895570711673353680629739196336287022354843285991616196648061755101141710042080417314215758558069203090118518555077249985096097844675243881267200 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS002G036082P05LogY * q11EdgeS002G036082P05LogP6) / ((1 : Rat) - (q11EdgeS002G036082P05LogY ^ 2)))) = N3.frac (2781241054951774504023643332906884655209552235615495234657556107673958167917751358235292007992566911720838452410592769524885331494458142941) (574561573947785355836676840314869598168143511177421642995808098324030877550570855021040208657107879279034601545059259277538624992548048922337621940633600) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge60 : (q11EdgeS002G036082P05LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS002G036082P05LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge61 : (q11EdgeS002G036082P05LogK : Rat) = N3.frac (1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS002G036082P05LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1278002827701 : Int) * 274877906944 - (319500706925 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge70 : (q11EdgeS002G036082P05LogUp - q11EdgeS002G036082P05LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1278002827700 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (319500706925 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 274877906944 * (1278002827700 : Int) = (1 : Int) * 1099511627776 * (319500706925 : Int) := rfl
  have hBridge76 : ((q11EdgeS002G036082P05LogUp - q11EdgeS002G036082P05LogDown) / q11EdgeS002G036082P05LogDown) = N3.frac (1) (1278002827700) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (419792232000995990172787440862183457782681240965392609572924472826020067411747085542500496893438150118989561836664710347972519318855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (574561573947785355836676840314869598168143511177421642995808098324030877550570855021040208657107879279034601545059259277538624992548048922337621940633600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (44241241193979472399424116704244959058947050360661466510677223570950377571393955836620096066597306704485664318969562964370474124426199767019996889428787200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((63150379022572811480109273165046860258003637005592168752595748754475597521135995373251209089066620310533154475616563739751606087848 : Int) * 574561573947785355836676840314869598168143511177421642995808098324030877550570855021040208657107879279034601545059259277538624992548048922337621940633600 - (2781241054951774504023643332906884655209552235615495234657556107673958167917751358235292007992566911720838452410592769524885331494458142941 : Int) * 419792232000995990172787440862183457782681240965392609572924472826020067411747085542500496893438150118989561836664710347972519318855) * (44241241193979472399424116704244959058947050360661466510677223570950377571393955836620096066597306704485664318969562964370474124426199767019996889428787200 : Int) = (6655318838348935585736631970811858535760875037690322845561537318075865193641134270673165196923241278515168135404147635304280227058980450753009189422288263 : Int) * 419792232000995990172787440862183457782681240965392609572924472826020067411747085542500496893438150118989561836664710347972519318855 * 574561573947785355836676840314869598168143511177421642995808098324030877550570855021040208657107879279034601545059259277538624992548048922337621940633600 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS002G036082P05LogY * q11EdgeS002G036082P05LogH0)) - ((2 : Rat) * ((q11EdgeS002G036082P05LogY * q11EdgeS002G036082P05LogP6) / ((1 : Rat) - (q11EdgeS002G036082P05LogY ^ 2))))) = N3.frac (6655318838348935585736631970811858535760875037690322845561537318075865193641134270673165196923241278515168135404147635304280227058980450753009189422288263) (44241241193979472399424116704244959058947050360661466510677223570950377571393955836620096066597306704485664318969562964370474124426199767019996889428787200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS002G036082P05LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (44241241193979472399424116704244959058947050360661466510677223570950377571393955836620096066597306704485664318969562964370474124426199767019996889428787200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (843834709052648017872316679081820660761776931012372331822914573115356017520789257748033448535867818917954717997924098288926584709667201366805970944000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((6655318838348935585736631970811858535760875037690322845561537318075865193641134270673165196923241278515168135404147635304280227058980450753009189422288263 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 44241241193979472399424116704244959058947050360661466510677223570950377571393955836620096066597306704485664318969562964370474124426199767019996889428787200) * (843834709052648017872316679081820660761776931012372331822914573115356017520789257748033448535867818917954717997924098288926584709667201366805970944000000000000000000000 : Int) = (711841782311025912220769010135499846978298924295909968347968312008281528736846890446435759081919277340232720365650073982550112883713890411384537183076656184724345876523 : Int) * 44241241193979472399424116704244959058947050360661466510677223570950377571393955836620096066597306704485664318969562964370474124426199767019996889428787200 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS002G036082P05LogY * q11EdgeS002G036082P05LogH0)) - ((2 : Rat) * ((q11EdgeS002G036082P05LogY * q11EdgeS002G036082P05LogP6) / ((1 : Rat) - (q11EdgeS002G036082P05LogY ^ 2))))) + ((q11EdgeS002G036082P05LogK : Rat) * L2.lo)) = N3.frac (711841782311025912220769010135499846978298924295909968347968312008281528736846890446435759081919277340232720365650073982550112883713890411384537183076656184724345876523) (843834709052648017872316679081820660761776931012372331822914573115356017520789257748033448535867818917954717997924098288926584709667201366805970944000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (419792232000995990172787440862183457782681240965392609572924472826020067411747085542500496893438150118989561836664710347972519318855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (574561573947785355836676840314869598168143511177421642995808098324030877550570855021040208657107879279034601545059259277538624992548048922337621940633600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (44241241193979472399424116704244959058947050360661466510677223570950377571393955836620096066597306704485664318969562964370474124426199767019996889428787200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((63150379022572811480109273165046860258003637005592168752595748754475597521135995373251209089066620310533154475616563739751606087848 : Int) * 574561573947785355836676840314869598168143511177421642995808098324030877550570855021040208657107879279034601545059259277538624992548048922337621940633600 + (2781241054951774504023643332906884655209552235615495234657556107673958167917751358235292007992566911720838452410592769524885331494458142941 : Int) * 419792232000995990172787440862183457782681240965392609572924472826020067411747085542500496893438150118989561836664710347972519318855) * (44241241193979472399424116704244959058947050360661466510677223570950377571393955836620096066597306704485664318969562964370474124426199767019996889428787200 : Int) = (6655318838349363896859094544085478176834142697927225116605822104342002457281716060231024530632409513484398990708552644425951458345487283094059335976301177 : Int) * 419792232000995990172787440862183457782681240965392609572924472826020067411747085542500496893438150118989561836664710347972519318855 * 574561573947785355836676840314869598168143511177421642995808098324030877550570855021040208657107879279034601545059259277538624992548048922337621940633600 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS002G036082P05LogY * q11EdgeS002G036082P05LogH0)) + ((2 : Rat) * ((q11EdgeS002G036082P05LogY * q11EdgeS002G036082P05LogP6) / ((1 : Rat) - (q11EdgeS002G036082P05LogY ^ 2))))) = N3.frac (6655318838349363896859094544085478176834142697927225116605822104342002457281716060231024530632409513484398990708552644425951458345487283094059335976301177) (44241241193979472399424116704244959058947050360661466510677223570950377571393955836620096066597306704485664318969562964370474124426199767019996889428787200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (44241241193979472399424116704244959058947050360661466510677223570950377571393955836620096066597306704485664318969562964370474124426199767019996889428787200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1278002827700 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (44241241193979472399424116704244959058947050360661466510677223570950377571393955836620096066597306704485664318969562964370474124426199767019996889428787200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((6655318838349363896859094544085478176834142697927225116605822104342002457281716060231024530632409513484398990708552644425951458345487283094059335976301177 : Int) * 1278002827700 + (1 : Int) * 44241241193979472399424116704244959058947050360661466510677223570950377571393955836620096066597306704485664318969562964370474124426199767019996889428787200) * (44241241193979472399424116704244959058947050360661466510677223570950377571393955836620096066597306704485664318969562964370474124426199767019996889428787200 : Int) = (6655318838383981379884229694496087958229264848218338318624491993479585954328739360468589377326073911287043466582340779017705275138994894301378576062689913 : Int) * 44241241193979472399424116704244959058947050360661466510677223570950377571393955836620096066597306704485664318969562964370474124426199767019996889428787200 * 1278002827700 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS002G036082P05LogY * q11EdgeS002G036082P05LogH0)) + ((2 : Rat) * ((q11EdgeS002G036082P05LogY * q11EdgeS002G036082P05LogP6) / ((1 : Rat) - (q11EdgeS002G036082P05LogY ^ 2))))) + ((q11EdgeS002G036082P05LogUp - q11EdgeS002G036082P05LogDown) / q11EdgeS002G036082P05LogDown)) = N3.frac (6655318838383981379884229694496087958229264848218338318624491993479585954328739360468589377326073911287043466582340779017705275138994894301378576062689913) (44241241193979472399424116704244959058947050360661466510677223570950377571393955836620096066597306704485664318969562964370474124426199767019996889428787200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS002G036082P05LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (44241241193979472399424116704244959058947050360661466510677223570950377571393955836620096066597306704485664318969562964370474124426199767019996889428787200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (843834709052648017872316679081820660761776931012372331822914573115356017520789257748033448535867818917954717997924098288926584709667201366805970944000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((6655318838383981379884229694496087958229264848218338318624491993479585954328739360468589377326073911287043466582340779017705275138994894301378576062689913 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 44241241193979472399424116704244959058947050360661466510677223570950377571393955836620096066597306704485664318969562964370474124426199767019996889428787200) * (843834709052648017872316679081820660761776931012372331822914573115356017520789257748033448535867818917954717997924098288926584709667201366805970944000000000000000000000 : Int) = (711841782311694357697145333165556016390297938716080951321484809158023316212400065673913301157538528374177716765430165276226693549282890779745816876009316283124843253717 : Int) * 44241241193979472399424116704244959058947050360661466510677223570950377571393955836620096066597306704485664318969562964370474124426199767019996889428787200 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS002G036082P05LogY * q11EdgeS002G036082P05LogH0)) + ((2 : Rat) * ((q11EdgeS002G036082P05LogY * q11EdgeS002G036082P05LogP6) / ((1 : Rat) - (q11EdgeS002G036082P05LogY ^ 2))))) + ((q11EdgeS002G036082P05LogUp - q11EdgeS002G036082P05LogDown) / q11EdgeS002G036082P05LogDown)) + ((q11EdgeS002G036082P05LogK : Rat) * L2.hi)) = N3.frac (711841782311694357697145333165556016390297938716080951321484809158023316212400065673913301157538528374177716765430165276226693549282890779745816876009316283124843253717) (843834709052648017872316679081820660761776931012372331822914573115356017520789257748033448535867818917954717997924098288926584709667201366805970944000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (843834709052648017872316679081820660761776931012372331822914573115356017520789257748033448535867818917954717997924098288926584709667201366805970944000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (927525626039 : Int) * 843834709052648017872316679081820660761776931012372331822914573115356017520789257748033448535867818917954717997924098288926584709667201366805970944000000000000000000000 ≤ (711841782311025912220769010135499846978298924295909968347968312008281528736846890446435759081919277340232720365650073982550112883713890411384537183076656184724345876523 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 270370470640036875952514997516574620787002868808194804255642538588336674313669131232353270563432755414288793127302452120573043391306086364168150637363280552637233102848 rfl
  have hInt114 : (711841782311025912220769010135499846978298924295909968347968312008281528736846890446435759081919277340232720365650073982550112883713890411384537183076656184724345876523 : Int) * 1099511627776 < ((927525626039 : Int)+1) * 843834709052648017872316679081820660761776931012372331822914573115356017520789257748033448535867818917954717997924098288926584709667201366805970944000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 573464238412611141919801681565246039974774062204177527567272034527019343207120126515680177972435063503665924870621646168353541318361115002637820306636719447362766897151 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS002G036082P05LogY * q11EdgeS002G036082P05LogH0)) - ((2 : Rat) * ((q11EdgeS002G036082P05LogY * q11EdgeS002G036082P05LogP6) / ((1 : Rat) - (q11EdgeS002G036082P05LogY ^ 2))))) + ((q11EdgeS002G036082P05LogK : Rat) * L2.lo))) = N3.frac (927525626039) 1099511627776 := root129_rdn_cert (927525626039 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (843834709052648017872316679081820660761776931012372331822914573115356017520789257748033448535867818917954717997924098288926584709667201366805970944000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((927525626041 : Int)-1) * 843834709052648017872316679081820660761776931012372331822914573115356017520789257748033448535867818917954717997924098288926584709667201366805970944000000000000000000000 < (711841782311694357697145333165556016390297938716080951321484809158023316212400065673913301157538528374177716765430165276226693549282890779745816876009316283124843253717 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 161499335397423546802853721333011091255120235248926952334985130806302157202071243531972209562398958869001901877601217121187530943693129824164727639418485719230832443391 rfl
  have hInt118 : (711841782311694357697145333165556016390297938716080951321484809158023316212400065673913301157538528374177716765430165276226693549282890779745816876009316283124843253717 : Int) * 1099511627776 ≤ (927525626041 : Int) * 843834709052648017872316679081820660761776931012372331822914573115356017520789257748033448535867818917954717997924098288926584709667201366805970944000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 682335373655224471069462957748809569506656695763445379487929442309053860318718014216061238973468860048952816120322881167739053765974071542641243304581514280769167556608 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS002G036082P05LogY * q11EdgeS002G036082P05LogH0)) + ((2 : Rat) * ((q11EdgeS002G036082P05LogY * q11EdgeS002G036082P05LogP6) / ((1 : Rat) - (q11EdgeS002G036082P05LogY ^ 2))))) + ((q11EdgeS002G036082P05LogUp - q11EdgeS002G036082P05LogDown) / q11EdgeS002G036082P05LogDown)) + ((q11EdgeS002G036082P05LogK : Rat) * L2.hi))) = N3.frac (927525626041) 1099511627776 := root129_rup_cert (927525626041 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS002G036082P05LogPositive.lo = N3.frac (927525626039) (1099511627776) := rfl
  have hBridge121 : q11EdgeS002G036082P05LogPositive.hi = N3.frac (927525626041) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (927525626039 : Int) * 1099511627776 = (927525626039 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS002G036082P05LogY * q11EdgeS002G036082P05LogH0)) - ((2 : Rat) * ((q11EdgeS002G036082P05LogY * q11EdgeS002G036082P05LogP6) / ((1 : Rat) - (q11EdgeS002G036082P05LogY ^ 2))))) + ((q11EdgeS002G036082P05LogK : Rat) * L2.lo))) = q11EdgeS002G036082P05LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (927525626041 : Int) * 1099511627776 = (927525626041 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS002G036082P05LogY * q11EdgeS002G036082P05LogH0)) + ((2 : Rat) * ((q11EdgeS002G036082P05LogY * q11EdgeS002G036082P05LogP6) / ((1 : Rat) - (q11EdgeS002G036082P05LogY ^ 2))))) + ((q11EdgeS002G036082P05LogUp - q11EdgeS002G036082P05LogDown) / q11EdgeS002G036082P05LogDown)) + ((q11EdgeS002G036082P05LogK : Rat) * L2.hi))) = q11EdgeS002G036082P05LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS002G036082P05LogValue : QI := ⟨((927525626039 : Rat) / 1099511627776), ((927525626041 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G036082P05LogValue_exact : logI q11EdgeS002G036082P05LogArgument = q11EdgeS002G036082P05LogValue := by
  refine q11LogI082_exact q11EdgeS002G036082P05LogArgument q11EdgeS002G036082P05LogK q11EdgeS002G036082P05LogPositive q11EdgeS002G036082P05LogValue q11EdgeS002G036082P05LogK_exact q11EdgeS002G036082P05LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G036082P05LogArgument = N3.frac (14763395081291616191441062325739253283328169) (6350738905069503577598960283702105006250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6350738905069503577598960283702105006250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6350738905069503577598960283702105006249999 rfl
  have hInt7 : (0 : Int) * 6350738905069503577598960283702105006250000 < (14763395081291616191441062325739253283328169 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14763395081291616191441062325739253283328168 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G036082P05LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G036082P05LogPositive.lo = N3.frac (927525626039) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G036082P05LogPositive.hi = N3.frac (927525626041) (1099511627776) := rfl
  have hBridge11 : q11EdgeS002G036082P05LogValue.lo = N3.frac (927525626039) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G036082P05LogValue.hi = N3.frac (927525626041) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (927525626039 : Int) * 1099511627776 = (927525626039 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G036082P05LogPositive.lo = q11EdgeS002G036082P05LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (927525626041 : Int) * 1099511627776 = (927525626041 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS002G036082P05LogPositive.hi = q11EdgeS002G036082P05LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G036082P05AtanMagnitude : Rat := ((3807927063325039028237 : Rat) / 512919644475000000000)
def q11EdgeS002G036082P05AtanReduced : Rat := ((512919644475000000000 : Rat) / 3807927063325039028237)
def q11EdgeS002G036082P05AtanRatio : Rat := ((-103308734436767001661 : Rat) / 926154582222068006644)
def q11EdgeS002G036082P05AtanDown : Rat := ((-122645999863 : Rat) / 1099511627776)
def q11EdgeS002G036082P05AtanUp : Rat := ((-61322999931 : Rat) / 549755813888)
def q11EdgeS002G036082P05AtanIndex : Nat := 1
theorem q11EdgeS002G036082P05AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G036082P05AtanArgument = q11EdgeS002G036082P05AtanMagnitude := by
  have hBridge1 : q11EdgeS002G036082P05AtanArgument = N3.frac (3807927063325039028237) (512919644475000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (512919644475000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 512919644474999999999 rfl
  have hInt5 : (0 : Int) * 512919644475000000000 ≤ (3807927063325039028237 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3807927063325039028237 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G036082P05AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G036082P05AtanMagnitude = N3.frac (3807927063325039028237) (512919644475000000000) := rfl
  have hInt8 : (512919644475000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (512919644475000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3807927063325039028237 : Int) * 512919644475000000000 = (3807927063325039028237 : Int) * 512919644475000000000 := rfl
  have hBridge11 : q11EdgeS002G036082P05AtanArgument = q11EdgeS002G036082P05AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G036082P05AtanReduced_exact : q11AtanPArg082 q11EdgeS002G036082P05AtanMagnitude = q11EdgeS002G036082P05AtanReduced := by
  have hBridge1 : q11EdgeS002G036082P05AtanMagnitude = N3.frac (3807927063325039028237) (512919644475000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (512919644475000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 512919644474999999999 rfl
  have hInt5 : (1 : Int) * 512919644475000000000 < (3807927063325039028237 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3295007418850039028236 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G036082P05AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (512919644475000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3807927063325039028237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3807927063325039028237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 512919644475000000000 * (3807927063325039028237 : Int) = (512919644475000000000 : Int) * 1 * (3807927063325039028237 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G036082P05AtanMagnitude) = N3.frac (512919644475000000000) (3807927063325039028237) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G036082P05AtanReduced = N3.frac (512919644475000000000) (3807927063325039028237) := rfl
  have hInt14 : (3807927063325039028237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3807927063325039028237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (512919644475000000000 : Int) * 3807927063325039028237 = (512919644475000000000 : Int) * 3807927063325039028237 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G036082P05AtanMagnitude) = q11EdgeS002G036082P05AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G036082P05AtanIndex_exact : atIdx q11EdgeS002G036082P05AtanReduced = q11EdgeS002G036082P05AtanIndex := by
  have hBridge1 : q11EdgeS002G036082P05AtanReduced = N3.frac (512919644475000000000) (3807927063325039028237) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (3807927063325039028237 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3807927063325039028236 rfl
  have hInt12 : (1 : Int) * 3807927063325039028237 ≤ (512919644475000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 295430092474960971763 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS002G036082P05AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (3807927063325039028237 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3807927063325039028236 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (512919644475000000000 : Int) * 8 < (3 : Int) * 3807927063325039028237 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7320424034175117084710 rfl
  have hBridge25 : q11EdgeS002G036082P05AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS002G036082P05AtanIndex]
theorem q11EdgeS002G036082P05AtanRatio_exact : (q11EdgeS002G036082P05AtanReduced - (q11EdgeS002G036082P05AtanIndex : Rat) / 4) / (1 + q11EdgeS002G036082P05AtanReduced * ((q11EdgeS002G036082P05AtanIndex : Rat) / 4)) = q11EdgeS002G036082P05AtanRatio := by
  have hBridge1 : q11EdgeS002G036082P05AtanReduced = N3.frac (512919644475000000000) (3807927063325039028237) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS002G036082P05AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS002G036082P05AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS002G036082P05AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G036082P05AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (3807927063325039028237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (15231708253300156112948 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((512919644475000000000 : Int) * 4 - (1 : Int) * 3807927063325039028237) * (15231708253300156112948 : Int) = (-1756248485425039028237 : Int) * 3807927063325039028237 * 4 := rfl
  have hBridge16 : (q11EdgeS002G036082P05AtanReduced - ((q11EdgeS002G036082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (-1756248485425039028237) (15231708253300156112948) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (3807927063325039028237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3807927063325039028237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (512919644475000000000 : Int) * (1 : Int) * (3807927063325039028237 : Int) = (128229911118750000000 : Int) * 3807927063325039028237 * 4 := rfl
  have hBridge22 : (q11EdgeS002G036082P05AtanReduced * ((q11EdgeS002G036082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (128229911118750000000) (3807927063325039028237) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (3807927063325039028237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3807927063325039028237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 3807927063325039028237 + (128229911118750000000 : Int) * 1) * (3807927063325039028237 : Int) = (3936156974443789028237 : Int) * 1 * 3807927063325039028237 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G036082P05AtanReduced * ((q11EdgeS002G036082P05AtanIndex : Rat) / (4 : Rat)))) = N3.frac (3936156974443789028237) (3807927063325039028237) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (15231708253300156112948 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (3807927063325039028237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (926154582222068006644 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3936156974443789028237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-1756248485425039028237 : Int) * 3807927063325039028237 * (926154582222068006644 : Int) = (-103308734436767001661 : Int) * 15231708253300156112948 * (3936156974443789028237 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G036082P05AtanReduced - ((q11EdgeS002G036082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G036082P05AtanReduced * ((q11EdgeS002G036082P05AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-103308734436767001661) (926154582222068006644) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G036082P05AtanRatio = N3.frac (-103308734436767001661) (926154582222068006644) := rfl
  have hInt35 : (926154582222068006644 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (926154582222068006644 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-103308734436767001661 : Int) * 926154582222068006644 = (-103308734436767001661 : Int) * 926154582222068006644 := rfl
  have hBridge38 : ((q11EdgeS002G036082P05AtanReduced - ((q11EdgeS002G036082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G036082P05AtanReduced * ((q11EdgeS002G036082P05AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G036082P05AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G036082P05AtanDown_exact : rdn q11EdgeS002G036082P05AtanRatio = q11EdgeS002G036082P05AtanDown := by
  have hBridge1 : q11EdgeS002G036082P05AtanRatio = N3.frac (-103308734436767001661) (926154582222068006644) := rfl
  have hInt2 : 0 < (926154582222068006644 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-122645999863 : Int) * 926154582222068006644 ≤ (-103308734436767001661 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 276382439307701353836 rfl
  have hInt4 : (-103308734436767001661 : Int) * 1099511627776 < ((-122645999863 : Int)+1) * 926154582222068006644 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 649772142914366652807 rfl
  have hBridge5 : (rdn q11EdgeS002G036082P05AtanRatio) = N3.frac (-122645999863) 1099511627776 := root129_rdn_cert (-122645999863 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G036082P05AtanDown = N3.frac (-122645999863) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-122645999863 : Int) * 1099511627776 = (-122645999863 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G036082P05AtanRatio) = q11EdgeS002G036082P05AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G036082P05AtanUp_exact : rup q11EdgeS002G036082P05AtanRatio = q11EdgeS002G036082P05AtanUp := by
  have hBridge1 : q11EdgeS002G036082P05AtanRatio = N3.frac (-103308734436767001661) (926154582222068006644) := rfl
  have hInt2 : 0 < (926154582222068006644 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-122645999862 : Int)-1) * 926154582222068006644 < (-103308734436767001661 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 276382439307701353835 rfl
  have hInt4 : (-103308734436767001661 : Int) * 1099511627776 ≤ (-122645999862 : Int) * 926154582222068006644 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 649772142914366652808 rfl
  have hBridge5 : (rup q11EdgeS002G036082P05AtanRatio) = N3.frac (-122645999862) 1099511627776 := root129_rup_cert (-122645999862 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G036082P05AtanUp = N3.frac (-61322999931) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-122645999862 : Int) * 549755813888 = (-61322999931 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G036082P05AtanRatio) = q11EdgeS002G036082P05AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G036082P05AtanH0 : Rat := ((8910660737057865010762991747625014433599571596079127124372235086992528680127284210226843955316340544578718666900868469912213 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS002G036082P05AtanH1 : Rat := ((2448809295343747646043914291387340271415957338630786277805115923724945468045461905307088961015596283 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS002G036082P05AtanH2 : Rat := ((1213647190708734641392911965528306400184961352195511788941371110097985745013 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS002G036082P05AtanH3 : Rat := ((143302693834511961959601232119599270914627510366879 : Rat) / (693 * 2 ^ 160))
def q11EdgeS002G036082P05AtanH4 : Rat := ((13162805644219365957599015 : Rat) / (99 * 2 ^ 80))
def q11EdgeS002G036082P05AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G036082P05AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G036082P05AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G036082P05AtanP1 : Rat := ((15042041282394996018769 : Rat) / (1 * 2 ^ 80))
def q11EdgeS002G036082P05AtanP2 : Rat := ((226263005941275296365253911498559360200275361 : Rat) / (1 * 2 ^ 160))
def q11EdgeS002G036082P05AtanP3 : Rat := ((3403457476047447262194444222648190251165785385887581400092524250609 : Rat) / (1 * 2 ^ 240))
def q11EdgeS002G036082P05AtanP4 : Rat := ((51194947857581580061735038754832771474922360571806663019741785407681653647968140223680321 : Rat) / (1 * 2 ^ 320))
def q11EdgeS002G036082P05AtanP5 : Rat := ((770076519123801384556237831633078195078963043256969671014857847321117818573188853446473883287518377931971944849 : Rat) / (1 * 2 ^ 400))
def q11EdgeS002G036082P05AtanP6 : Rat := ((11583522791263260054465077953163731592391578563088344255298837925828155882902012262159303770901826304526304706717534882150757036870881 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS002G036082P05AtanH6_exact : hsum (-q11EdgeS002G036082P05AtanDown ^ 2) 6 0 = q11EdgeS002G036082P05AtanH6 := by
  have hBridge1 : q11EdgeS002G036082P05AtanDown = N3.frac (-122645999863) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-122645999863 : Int) * (-122645999863 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15042041282394996018769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G036082P05AtanDown * q11EdgeS002G036082P05AtanDown) = N3.frac (15042041282394996018769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G036082P05AtanDown ^ 2) = (q11EdgeS002G036082P05AtanDown * q11EdgeS002G036082P05AtanDown) := pow_two q11EdgeS002G036082P05AtanDown
  have hBridge8 : (q11EdgeS002G036082P05AtanDown ^ 2) = N3.frac (15042041282394996018769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G036082P05AtanDown ^ 2)) = N3.frac (-15042041282394996018769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15042041282394996018769) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G036082P05AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G036082P05AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G036082P05AtanH5_exact : hsum (-q11EdgeS002G036082P05AtanDown ^ 2) 5 1 = q11EdgeS002G036082P05AtanH5 := by
  have hBridge1 : q11EdgeS002G036082P05AtanDown = N3.frac (-122645999863) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-122645999863 : Int) * (-122645999863 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15042041282394996018769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G036082P05AtanDown * q11EdgeS002G036082P05AtanDown) = N3.frac (15042041282394996018769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G036082P05AtanDown ^ 2) = (q11EdgeS002G036082P05AtanDown * q11EdgeS002G036082P05AtanDown) := pow_two q11EdgeS002G036082P05AtanDown
  have hBridge8 : (q11EdgeS002G036082P05AtanDown ^ 2) = N3.frac (15042041282394996018769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G036082P05AtanDown ^ 2)) = N3.frac (-15042041282394996018769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15042041282394996018769) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G036082P05AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G036082P05AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-15042041282394996018769 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G036082P05AtanDown ^ 2)) * q11EdgeS002G036082P05AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G036082P05AtanDown ^ 2)) * q11EdgeS002G036082P05AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G036082P05AtanDown ^ 2)) * q11EdgeS002G036082P05AtanH6)) = q11EdgeS002G036082P05AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G036082P05AtanDown ^ 2) 5 0 q11EdgeS002G036082P05AtanH6 q11EdgeS002G036082P05AtanH5 q11EdgeS002G036082P05AtanH6_exact hBridge33
private theorem root158SharedFracBridge_39b7375d0700a3f8 : q11EdgeS002G036082P05AtanH4 = N3.frac (13162805644219365957599015) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G036082P05AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G036082P05AtanH4_exact : hsum (-q11EdgeS002G036082P05AtanDown ^ 2) 4 2 = q11EdgeS002G036082P05AtanH4 := by
  have hBridge1 : q11EdgeS002G036082P05AtanDown = N3.frac (-122645999863) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-122645999863 : Int) * (-122645999863 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15042041282394996018769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G036082P05AtanDown * q11EdgeS002G036082P05AtanDown) = N3.frac (15042041282394996018769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G036082P05AtanDown ^ 2) = (q11EdgeS002G036082P05AtanDown * q11EdgeS002G036082P05AtanDown) := pow_two q11EdgeS002G036082P05AtanDown
  have hBridge8 : (q11EdgeS002G036082P05AtanDown ^ 2) = N3.frac (15042041282394996018769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G036082P05AtanDown ^ 2)) = N3.frac (-15042041282394996018769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15042041282394996018769) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G036082P05AtanH4 = N3.frac (13162805644219365957599015) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_39b7375d0700a3f8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G036082P05AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-15042041282394996018769 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-15042041282394996018769 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G036082P05AtanDown ^ 2)) * q11EdgeS002G036082P05AtanH5) = N3.frac (-15042041282394996018769) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-15042041282394996018769 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13162805644219365957599015 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G036082P05AtanDown ^ 2)) * q11EdgeS002G036082P05AtanH5)) = N3.frac (13162805644219365957599015) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13162805644219365957599015 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13162805644219365957599015 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G036082P05AtanDown ^ 2)) * q11EdgeS002G036082P05AtanH5)) = q11EdgeS002G036082P05AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G036082P05AtanDown ^ 2) 4 1 q11EdgeS002G036082P05AtanH5 q11EdgeS002G036082P05AtanH4 q11EdgeS002G036082P05AtanH5_exact hBridge33
private theorem root158SharedFracBridge_524e0cd52717b7bb : q11EdgeS002G036082P05AtanH3 = N3.frac (143302693834511961959601232119599270914627510366879) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G036082P05AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G036082P05AtanH3_exact : hsum (-q11EdgeS002G036082P05AtanDown ^ 2) 3 3 = q11EdgeS002G036082P05AtanH3 := by
  have hBridge1 : q11EdgeS002G036082P05AtanDown = N3.frac (-122645999863) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-122645999863 : Int) * (-122645999863 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15042041282394996018769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G036082P05AtanDown * q11EdgeS002G036082P05AtanDown) = N3.frac (15042041282394996018769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G036082P05AtanDown ^ 2) = (q11EdgeS002G036082P05AtanDown * q11EdgeS002G036082P05AtanDown) := pow_two q11EdgeS002G036082P05AtanDown
  have hBridge8 : (q11EdgeS002G036082P05AtanDown ^ 2) = N3.frac (15042041282394996018769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G036082P05AtanDown ^ 2)) = N3.frac (-15042041282394996018769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15042041282394996018769) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G036082P05AtanH3 = N3.frac (143302693834511961959601232119599270914627510366879) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_524e0cd52717b7bb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G036082P05AtanH4 = N3.frac (13162805644219365957599015) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_39b7375d0700a3f8
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-15042041282394996018769 : Int) * (13162805644219365957599015 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-197995465892489563223366617044678290187115912535 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G036082P05AtanDown ^ 2)) * q11EdgeS002G036082P05AtanH4) = N3.frac (-197995465892489563223366617044678290187115912535) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-197995465892489563223366617044678290187115912535 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143302693834511961959601232119599270914627510366879 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G036082P05AtanDown ^ 2)) * q11EdgeS002G036082P05AtanH4)) = N3.frac (143302693834511961959601232119599270914627510366879) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143302693834511961959601232119599270914627510366879 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143302693834511961959601232119599270914627510366879 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G036082P05AtanDown ^ 2)) * q11EdgeS002G036082P05AtanH4)) = q11EdgeS002G036082P05AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G036082P05AtanDown ^ 2) 3 2 q11EdgeS002G036082P05AtanH4 q11EdgeS002G036082P05AtanH3 q11EdgeS002G036082P05AtanH4_exact hBridge33
private theorem root158SharedFracBridge_13c20d209f80a1e3 : q11EdgeS002G036082P05AtanH2 = N3.frac (1213647190708734641392911965528306400184961352195511788941371110097985745013) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G036082P05AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G036082P05AtanH2_exact : hsum (-q11EdgeS002G036082P05AtanDown ^ 2) 2 4 = q11EdgeS002G036082P05AtanH2 := by
  have hBridge1 : q11EdgeS002G036082P05AtanDown = N3.frac (-122645999863) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-122645999863 : Int) * (-122645999863 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15042041282394996018769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G036082P05AtanDown * q11EdgeS002G036082P05AtanDown) = N3.frac (15042041282394996018769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G036082P05AtanDown ^ 2) = (q11EdgeS002G036082P05AtanDown * q11EdgeS002G036082P05AtanDown) := pow_two q11EdgeS002G036082P05AtanDown
  have hBridge8 : (q11EdgeS002G036082P05AtanDown ^ 2) = N3.frac (15042041282394996018769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G036082P05AtanDown ^ 2)) = N3.frac (-15042041282394996018769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15042041282394996018769) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G036082P05AtanH2 = N3.frac (1213647190708734641392911965528306400184961352195511788941371110097985745013) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_13c20d209f80a1e3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G036082P05AtanH3 = N3.frac (143302693834511961959601232119599270914627510366879) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_524e0cd52717b7bb
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-15042041282394996018769 : Int) * (143302693834511961959601232119599270914627510366879 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-2155565036537139801662640497307226256696997667858429807380397479559951951 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G036082P05AtanDown ^ 2)) * q11EdgeS002G036082P05AtanH3) = N3.frac (-2155565036537139801662640497307226256696997667858429807380397479559951951) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-2155565036537139801662640497307226256696997667858429807380397479559951951 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1213647190708734641392911965528306400184961352195511788941371110097985745013 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G036082P05AtanDown ^ 2)) * q11EdgeS002G036082P05AtanH3)) = N3.frac (1213647190708734641392911965528306400184961352195511788941371110097985745013) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1213647190708734641392911965528306400184961352195511788941371110097985745013 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1213647190708734641392911965528306400184961352195511788941371110097985745013 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G036082P05AtanDown ^ 2)) * q11EdgeS002G036082P05AtanH3)) = q11EdgeS002G036082P05AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G036082P05AtanDown ^ 2) 2 3 q11EdgeS002G036082P05AtanH3 q11EdgeS002G036082P05AtanH2 q11EdgeS002G036082P05AtanH3_exact hBridge33
private theorem root158SharedFracBridge_1ffa9831da618fb8 : q11EdgeS002G036082P05AtanH1 = N3.frac (2448809295343747646043914291387340271415957338630786277805115923724945468045461905307088961015596283) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G036082P05AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G036082P05AtanH1_exact : hsum (-q11EdgeS002G036082P05AtanDown ^ 2) 1 5 = q11EdgeS002G036082P05AtanH1 := by
  have hBridge1 : q11EdgeS002G036082P05AtanDown = N3.frac (-122645999863) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-122645999863 : Int) * (-122645999863 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15042041282394996018769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G036082P05AtanDown * q11EdgeS002G036082P05AtanDown) = N3.frac (15042041282394996018769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G036082P05AtanDown ^ 2) = (q11EdgeS002G036082P05AtanDown * q11EdgeS002G036082P05AtanDown) := pow_two q11EdgeS002G036082P05AtanDown
  have hBridge8 : (q11EdgeS002G036082P05AtanDown ^ 2) = N3.frac (15042041282394996018769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G036082P05AtanDown ^ 2)) = N3.frac (-15042041282394996018769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15042041282394996018769) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G036082P05AtanH1 = N3.frac (2448809295343747646043914291387340271415957338630786277805115923724945468045461905307088961015596283) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_1ffa9831da618fb8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G036082P05AtanH2 = N3.frac (1213647190708734641392911965528306400184961352195511788941371110097985745013) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_13c20d209f80a1e3
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-15042041282394996018769 : Int) * (1213647190708734641392911965528306400184961352195511788941371110097985745013 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-18255731144903499122335779238492420950166384691147671483717133309718315231177929969432249396148997 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G036082P05AtanDown ^ 2)) * q11EdgeS002G036082P05AtanH2) = N3.frac (-18255731144903499122335779238492420950166384691147671483717133309718315231177929969432249396148997) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-18255731144903499122335779238492420950166384691147671483717133309718315231177929969432249396148997 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2448809295343747646043914291387340271415957338630786277805115923724945468045461905307088961015596283 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G036082P05AtanDown ^ 2)) * q11EdgeS002G036082P05AtanH2)) = N3.frac (2448809295343747646043914291387340271415957338630786277805115923724945468045461905307088961015596283) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2448809295343747646043914291387340271415957338630786277805115923724945468045461905307088961015596283 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2448809295343747646043914291387340271415957338630786277805115923724945468045461905307088961015596283 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G036082P05AtanDown ^ 2)) * q11EdgeS002G036082P05AtanH2)) = q11EdgeS002G036082P05AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G036082P05AtanDown ^ 2) 1 4 q11EdgeS002G036082P05AtanH2 q11EdgeS002G036082P05AtanH1 q11EdgeS002G036082P05AtanH2_exact hBridge33
private theorem root158SharedFracBridge_4c2618978e751342 : q11EdgeS002G036082P05AtanH0 = N3.frac (8910660737057865010762991747625014433599571596079127124372235086992528680127284210226843955316340544578718666900868469912213) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G036082P05AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G036082P05AtanH0_exact : hsum (-q11EdgeS002G036082P05AtanDown ^ 2) 0 6 = q11EdgeS002G036082P05AtanH0 := by
  have hBridge1 : q11EdgeS002G036082P05AtanDown = N3.frac (-122645999863) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-122645999863 : Int) * (-122645999863 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15042041282394996018769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G036082P05AtanDown * q11EdgeS002G036082P05AtanDown) = N3.frac (15042041282394996018769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G036082P05AtanDown ^ 2) = (q11EdgeS002G036082P05AtanDown * q11EdgeS002G036082P05AtanDown) := pow_two q11EdgeS002G036082P05AtanDown
  have hBridge8 : (q11EdgeS002G036082P05AtanDown ^ 2) = N3.frac (15042041282394996018769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G036082P05AtanDown ^ 2)) = N3.frac (-15042041282394996018769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15042041282394996018769) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G036082P05AtanH0 = N3.frac (8910660737057865010762991747625014433599571596079127124372235086992528680127284210226843955316340544578718666900868469912213) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_4c2618978e751342
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G036082P05AtanH1 = N3.frac (2448809295343747646043914291387340271415957338630786277805115923724945468045461905307088961015596283) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_1ffa9831da618fb8
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-15042041282394996018769 : Int) * (2448809295343747646043914291387340271415957338630786277805115923724945468045461905307088961015596283 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-36835090513273252394768183365421710952858976074132347585999583420815330161070529164877193799337041346685823984701594635627 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G036082P05AtanDown ^ 2)) * q11EdgeS002G036082P05AtanH1) = N3.frac (-36835090513273252394768183365421710952858976074132347585999583420815330161070529164877193799337041346685823984701594635627) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-36835090513273252394768183365421710952858976074132347585999583420815330161070529164877193799337041346685823984701594635627 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8910660737057865010762991747625014433599571596079127124372235086992528680127284210226843955316340544578718666900868469912213 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G036082P05AtanDown ^ 2)) * q11EdgeS002G036082P05AtanH1)) = N3.frac (8910660737057865010762991747625014433599571596079127124372235086992528680127284210226843955316340544578718666900868469912213) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8910660737057865010762991747625014433599571596079127124372235086992528680127284210226843955316340544578718666900868469912213 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8910660737057865010762991747625014433599571596079127124372235086992528680127284210226843955316340544578718666900868469912213 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G036082P05AtanDown ^ 2)) * q11EdgeS002G036082P05AtanH1)) = q11EdgeS002G036082P05AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G036082P05AtanDown ^ 2) 0 5 q11EdgeS002G036082P05AtanH1 q11EdgeS002G036082P05AtanH0 q11EdgeS002G036082P05AtanH1_exact hBridge33
theorem q11EdgeS002G036082P05AtanP0_exact : (q11EdgeS002G036082P05AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G036082P05AtanP0 := by
  have hBridge1 : q11EdgeS002G036082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G036082P05AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_ea84a1103b995c69 : q11EdgeS002G036082P05AtanP1 = N3.frac (15042041282394996018769) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G036082P05AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G036082P05AtanP1_exact : (q11EdgeS002G036082P05AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G036082P05AtanP1 := by
  have hBridge1 : q11EdgeS002G036082P05AtanP1 = N3.frac (15042041282394996018769) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ea84a1103b995c69
  have hBridge2 : q11EdgeS002G036082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G036082P05AtanDown = N3.frac (-122645999863) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-122645999863 : Int) * (-122645999863 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15042041282394996018769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G036082P05AtanDown * q11EdgeS002G036082P05AtanDown) = N3.frac (15042041282394996018769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G036082P05AtanDown ^ 2) = (q11EdgeS002G036082P05AtanDown * q11EdgeS002G036082P05AtanDown) := pow_two q11EdgeS002G036082P05AtanDown
  have hBridge10 : (q11EdgeS002G036082P05AtanDown ^ 2) = N3.frac (15042041282394996018769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (15042041282394996018769 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15042041282394996018769 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G036082P05AtanP0 * (q11EdgeS002G036082P05AtanDown ^ 2)) = N3.frac (15042041282394996018769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (15042041282394996018769 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (15042041282394996018769 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G036082P05AtanP0 * (q11EdgeS002G036082P05AtanDown ^ 2)) = q11EdgeS002G036082P05AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G036082P05AtanDown ^ 2) 0 q11EdgeS002G036082P05AtanP0 q11EdgeS002G036082P05AtanP1 q11EdgeS002G036082P05AtanP0_exact hBridge19
private theorem root158SharedFracBridge_b9957b53b3e79a2c : q11EdgeS002G036082P05AtanP2 = N3.frac (226263005941275296365253911498559360200275361) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G036082P05AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G036082P05AtanP2_exact : (q11EdgeS002G036082P05AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G036082P05AtanP2 := by
  have hBridge1 : q11EdgeS002G036082P05AtanP2 = N3.frac (226263005941275296365253911498559360200275361) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_b9957b53b3e79a2c
  have hBridge2 : q11EdgeS002G036082P05AtanP1 = N3.frac (15042041282394996018769) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ea84a1103b995c69
  have hBridge3 : q11EdgeS002G036082P05AtanDown = N3.frac (-122645999863) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-122645999863 : Int) * (-122645999863 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15042041282394996018769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G036082P05AtanDown * q11EdgeS002G036082P05AtanDown) = N3.frac (15042041282394996018769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G036082P05AtanDown ^ 2) = (q11EdgeS002G036082P05AtanDown * q11EdgeS002G036082P05AtanDown) := pow_two q11EdgeS002G036082P05AtanDown
  have hBridge10 : (q11EdgeS002G036082P05AtanDown ^ 2) = N3.frac (15042041282394996018769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (15042041282394996018769 : Int) * (15042041282394996018769 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (226263005941275296365253911498559360200275361 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G036082P05AtanP1 * (q11EdgeS002G036082P05AtanDown ^ 2)) = N3.frac (226263005941275296365253911498559360200275361) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (226263005941275296365253911498559360200275361 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (226263005941275296365253911498559360200275361 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G036082P05AtanP1 * (q11EdgeS002G036082P05AtanDown ^ 2)) = q11EdgeS002G036082P05AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G036082P05AtanDown ^ 2) 1 q11EdgeS002G036082P05AtanP1 q11EdgeS002G036082P05AtanP2 q11EdgeS002G036082P05AtanP1_exact hBridge19
private theorem root158SharedFracBridge_561117ed990d97c3 : q11EdgeS002G036082P05AtanP3 = N3.frac (3403457476047447262194444222648190251165785385887581400092524250609) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G036082P05AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G036082P05AtanP3_exact : (q11EdgeS002G036082P05AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G036082P05AtanP3 := by
  have hBridge1 : q11EdgeS002G036082P05AtanP3 = N3.frac (3403457476047447262194444222648190251165785385887581400092524250609) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_561117ed990d97c3
  have hBridge2 : q11EdgeS002G036082P05AtanP2 = N3.frac (226263005941275296365253911498559360200275361) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_b9957b53b3e79a2c
  have hBridge3 : q11EdgeS002G036082P05AtanDown = N3.frac (-122645999863) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-122645999863 : Int) * (-122645999863 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15042041282394996018769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G036082P05AtanDown * q11EdgeS002G036082P05AtanDown) = N3.frac (15042041282394996018769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G036082P05AtanDown ^ 2) = (q11EdgeS002G036082P05AtanDown * q11EdgeS002G036082P05AtanDown) := pow_two q11EdgeS002G036082P05AtanDown
  have hBridge10 : (q11EdgeS002G036082P05AtanDown ^ 2) = N3.frac (15042041282394996018769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (226263005941275296365253911498559360200275361 : Int) * (15042041282394996018769 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (3403457476047447262194444222648190251165785385887581400092524250609 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G036082P05AtanP2 * (q11EdgeS002G036082P05AtanDown ^ 2)) = N3.frac (3403457476047447262194444222648190251165785385887581400092524250609) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3403457476047447262194444222648190251165785385887581400092524250609 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (3403457476047447262194444222648190251165785385887581400092524250609 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G036082P05AtanP2 * (q11EdgeS002G036082P05AtanDown ^ 2)) = q11EdgeS002G036082P05AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G036082P05AtanDown ^ 2) 2 q11EdgeS002G036082P05AtanP2 q11EdgeS002G036082P05AtanP3 q11EdgeS002G036082P05AtanP2_exact hBridge19
private theorem root158SharedFracBridge_2b9d2b415f2a79f7 : q11EdgeS002G036082P05AtanP4 = N3.frac (51194947857581580061735038754832771474922360571806663019741785407681653647968140223680321) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G036082P05AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G036082P05AtanP4_exact : (q11EdgeS002G036082P05AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G036082P05AtanP4 := by
  have hBridge1 : q11EdgeS002G036082P05AtanP4 = N3.frac (51194947857581580061735038754832771474922360571806663019741785407681653647968140223680321) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_2b9d2b415f2a79f7
  have hBridge2 : q11EdgeS002G036082P05AtanP3 = N3.frac (3403457476047447262194444222648190251165785385887581400092524250609) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_561117ed990d97c3
  have hBridge3 : q11EdgeS002G036082P05AtanDown = N3.frac (-122645999863) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-122645999863 : Int) * (-122645999863 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15042041282394996018769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G036082P05AtanDown * q11EdgeS002G036082P05AtanDown) = N3.frac (15042041282394996018769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G036082P05AtanDown ^ 2) = (q11EdgeS002G036082P05AtanDown * q11EdgeS002G036082P05AtanDown) := pow_two q11EdgeS002G036082P05AtanDown
  have hBridge10 : (q11EdgeS002G036082P05AtanDown ^ 2) = N3.frac (15042041282394996018769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3403457476047447262194444222648190251165785385887581400092524250609 : Int) * (15042041282394996018769 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (51194947857581580061735038754832771474922360571806663019741785407681653647968140223680321 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G036082P05AtanP3 * (q11EdgeS002G036082P05AtanDown ^ 2)) = N3.frac (51194947857581580061735038754832771474922360571806663019741785407681653647968140223680321) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (51194947857581580061735038754832771474922360571806663019741785407681653647968140223680321 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (51194947857581580061735038754832771474922360571806663019741785407681653647968140223680321 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G036082P05AtanP3 * (q11EdgeS002G036082P05AtanDown ^ 2)) = q11EdgeS002G036082P05AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G036082P05AtanDown ^ 2) 3 q11EdgeS002G036082P05AtanP3 q11EdgeS002G036082P05AtanP4 q11EdgeS002G036082P05AtanP3_exact hBridge19
private theorem root158SharedFracBridge_1cc39e19e4fdd294 : q11EdgeS002G036082P05AtanP5 = N3.frac (770076519123801384556237831633078195078963043256969671014857847321117818573188853446473883287518377931971944849) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G036082P05AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G036082P05AtanP5_exact : (q11EdgeS002G036082P05AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G036082P05AtanP5 := by
  have hBridge1 : q11EdgeS002G036082P05AtanP5 = N3.frac (770076519123801384556237831633078195078963043256969671014857847321117818573188853446473883287518377931971944849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_1cc39e19e4fdd294
  have hBridge2 : q11EdgeS002G036082P05AtanP4 = N3.frac (51194947857581580061735038754832771474922360571806663019741785407681653647968140223680321) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_2b9d2b415f2a79f7
  have hBridge3 : q11EdgeS002G036082P05AtanDown = N3.frac (-122645999863) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-122645999863 : Int) * (-122645999863 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15042041282394996018769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G036082P05AtanDown * q11EdgeS002G036082P05AtanDown) = N3.frac (15042041282394996018769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G036082P05AtanDown ^ 2) = (q11EdgeS002G036082P05AtanDown * q11EdgeS002G036082P05AtanDown) := pow_two q11EdgeS002G036082P05AtanDown
  have hBridge10 : (q11EdgeS002G036082P05AtanDown ^ 2) = N3.frac (15042041282394996018769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (51194947857581580061735038754832771474922360571806663019741785407681653647968140223680321 : Int) * (15042041282394996018769 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (770076519123801384556237831633078195078963043256969671014857847321117818573188853446473883287518377931971944849 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G036082P05AtanP4 * (q11EdgeS002G036082P05AtanDown ^ 2)) = N3.frac (770076519123801384556237831633078195078963043256969671014857847321117818573188853446473883287518377931971944849) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (770076519123801384556237831633078195078963043256969671014857847321117818573188853446473883287518377931971944849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (770076519123801384556237831633078195078963043256969671014857847321117818573188853446473883287518377931971944849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G036082P05AtanP4 * (q11EdgeS002G036082P05AtanDown ^ 2)) = q11EdgeS002G036082P05AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G036082P05AtanDown ^ 2) 4 q11EdgeS002G036082P05AtanP4 q11EdgeS002G036082P05AtanP5 q11EdgeS002G036082P05AtanP4_exact hBridge19
private theorem root158SharedFracBridge_bb973324ede68fc7 : q11EdgeS002G036082P05AtanP6 = N3.frac (11583522791263260054465077953163731592391578563088344255298837925828155882902012262159303770901826304526304706717534882150757036870881) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS002G036082P05AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G036082P05AtanP6_exact : (q11EdgeS002G036082P05AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G036082P05AtanP6 := by
  have hBridge1 : q11EdgeS002G036082P05AtanP6 = N3.frac (11583522791263260054465077953163731592391578563088344255298837925828155882902012262159303770901826304526304706717534882150757036870881) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_bb973324ede68fc7
  have hBridge2 : q11EdgeS002G036082P05AtanP5 = N3.frac (770076519123801384556237831633078195078963043256969671014857847321117818573188853446473883287518377931971944849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_1cc39e19e4fdd294
  have hBridge3 : q11EdgeS002G036082P05AtanDown = N3.frac (-122645999863) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-122645999863 : Int) * (-122645999863 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15042041282394996018769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G036082P05AtanDown * q11EdgeS002G036082P05AtanDown) = N3.frac (15042041282394996018769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G036082P05AtanDown ^ 2) = (q11EdgeS002G036082P05AtanDown * q11EdgeS002G036082P05AtanDown) := pow_two q11EdgeS002G036082P05AtanDown
  have hBridge10 : (q11EdgeS002G036082P05AtanDown ^ 2) = N3.frac (15042041282394996018769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (770076519123801384556237831633078195078963043256969671014857847321117818573188853446473883287518377931971944849 : Int) * (15042041282394996018769 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (11583522791263260054465077953163731592391578563088344255298837925828155882902012262159303770901826304526304706717534882150757036870881 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G036082P05AtanP5 * (q11EdgeS002G036082P05AtanDown ^ 2)) = N3.frac (11583522791263260054465077953163731592391578563088344255298837925828155882902012262159303770901826304526304706717534882150757036870881) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11583522791263260054465077953163731592391578563088344255298837925828155882902012262159303770901826304526304706717534882150757036870881 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (11583522791263260054465077953163731592391578563088344255298837925828155882902012262159303770901826304526304706717534882150757036870881 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G036082P05AtanP5 * (q11EdgeS002G036082P05AtanDown ^ 2)) = q11EdgeS002G036082P05AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G036082P05AtanDown ^ 2) 5 q11EdgeS002G036082P05AtanP5 q11EdgeS002G036082P05AtanP6 q11EdgeS002G036082P05AtanP5_exact hBridge19
def q11EdgeS002G036082P05AtanSeries : QI := ⟨((-17175377936057466086574615584197478629411607934169837831616978468298762271483446353324859323087124797958956860839032106185760020740935315391371238271760942578767 : Rat) / (45045 * 2 ^ 520)), ((-17175377935907001661074366319125153160945923474744483835908738997240013058912124491420431696847971414514196373645881218137450232396941662208880069825611504731057 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS002G036082P05AtanShifted : QI := ⟨((1974235765193640675844666459722331264311454393203320619900352181850416591280783172149027085894849748584630137265133544040060368456039298720241551859258369911280893488325159649 : Rat) / (4295825958251953125 * 2 ^ 520)), ((1974235765207990081687397370564550500978805560969889314318319137431481235592449228631670253289039659503115891870116502688480902655813364542153681108411189932743085747577066783 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS002G036082P05AtanPositive : QI := ⟨((21187137213252506848285571257300847955950627252962037243569463189241135918592252423976935694410847691983560934127736591721748312803918730864950090870203754210741833984568945377 : Rat) / (4295825958251953125 * 2 ^ 520)), ((21187137213266856254202027108109408047885350485675405539893229465304205489625055910297524035234561885564405139387129726749599692346955768386167315779911277997247618006452573471 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS002G036082P05AtanValue : QI := ⟨((1579893027779 : Rat) / 1099511627776), ((1579893027781 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_9d3bd52c08aeba88 : q11EdgeS002G036082P05AtanSeries.lo = N3.frac (-17175377936057466086574615584197478629411607934169837831616978468298762271483446353324859323087124797958956860839032106185760020740935315391371238271760942578767) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G036082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_44b5467ffae0ce67 : q11EdgeS002G036082P05AtanSeries.hi = N3.frac (-17175377935907001661074366319125153160945923474744483835908738997240013058912124491420431696847971414514196373645881218137450232396941662208880069825611504731057) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G036082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G036082P05AtanSeries_exact : atser q11EdgeS002G036082P05AtanRatio = q11EdgeS002G036082P05AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G036082P05AtanRatio q11EdgeS002G036082P05AtanDown q11EdgeS002G036082P05AtanUp q11EdgeS002G036082P05AtanH0 q11EdgeS002G036082P05AtanP6 q11EdgeS002G036082P05AtanSeries
    q11EdgeS002G036082P05AtanDown_exact q11EdgeS002G036082P05AtanUp_exact q11EdgeS002G036082P05AtanH0_exact q11EdgeS002G036082P05AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G036082P05AtanDown = N3.frac (-122645999863) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G036082P05AtanUp = N3.frac (-61322999931) (549755813888) := rfl
  have hBridge6 : q11EdgeS002G036082P05AtanH0 = N3.frac (8910660737057865010762991747625014433599571596079127124372235086992528680127284210226843955316340544578718666900868469912213) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_4c2618978e751342
  have hBridge7 : q11EdgeS002G036082P05AtanP6 = N3.frac (11583522791263260054465077953163731592391578563088344255298837925828155882902012262159303770901826304526304706717534882150757036870881) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_bb973324ede68fc7
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-122645999863 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 122645999862 rfl
  have hBridge11 : q11EdgeS002G036082P05AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-122645999863 : Int) * (8910660737057865010762991747625014433599571596079127124372235086992528680127284210226843955316340544578718666900868469912213 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (-1092856895536438391133110379404687650798626080569579316632916728440289465584914470070043566942650280552062875013439456995434295220026819 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G036082P05AtanDown * q11EdgeS002G036082P05AtanH0) = N3.frac (-1092856895536438391133110379404687650798626080569579316632916728440289465584914470070043566942650280552062875013439456995434295220026819) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS002G036082P05AtanDown) = N3.frac (122645999863) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-122645999863) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (122645999863 : Int) * (11583522791263260054465077953163731592391578563088344255298837925828155882902012262159303770901826304526304706717534882150757036870881 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (1420672734670331170236857323182003345297026316290886806392278113275179210575942839947214290370200772331382963339975038335959468689412357074689303 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS002G036082P05AtanDown) * q11EdgeS002G036082P05AtanP6) = N3.frac (1420672734670331170236857323182003345297026316290886806392278113275179210575942839947214290370200772331382963339975038335959468689412357074689303) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1420672734670331170236857323182003345297026316290886806392278113275179210575942839947214290370200772331382963339975038335959468689412357074689303 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (1420672734670331170236857323182003345297026316290886806392278113275179210575942839947214290370200772331382963339975038335959468689412357074689303 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS002G036082P05AtanDown) * q11EdgeS002G036082P05AtanP6) / (13 : Rat)) = N3.frac (1420672734670331170236857323182003345297026316290886806392278113275179210575942839947214290370200772331382963339975038335959468689412357074689303) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-1092856895536438391133110379404687650798626080569579316632916728440289465584914470070043566942650280552062875013439456995434295220026819 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (1420672734670331170236857323182003345297026316290886806392278113275179210575942839947214290370200772331382963339975038335959468689412357074689303 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-17175377936057466086574615584197478629411607934169837831616978468298762271483446353324859323087124797958956860839032106185760020740935315391371238271760942578767 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS002G036082P05AtanDown * q11EdgeS002G036082P05AtanH0) - (((-q11EdgeS002G036082P05AtanDown) * q11EdgeS002G036082P05AtanP6) / (13 : Rat))) = N3.frac (-17175377936057466086574615584197478629411607934169837831616978468298762271483446353324859323087124797958956860839032106185760020740935315391371238271760942578767) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-1092856895536438391133110379404687650798626080569579316632916728440289465584914470070043566942650280552062875013439456995434295220026819 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (1420672734670331170236857323182003345297026316290886806392278113275179210575942839947214290370200772331382963339975038335959468689412357074689303 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-17175377936047620824523350189187737208161956650986929439245082622730463784158449361395568039206290602926691369486775622249813993725267116273353610637233345708977 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS002G036082P05AtanDown * q11EdgeS002G036082P05AtanH0) + (((-q11EdgeS002G036082P05AtanDown) * q11EdgeS002G036082P05AtanP6) / (13 : Rat))) = N3.frac (-17175377936047620824523350189187737208161956650986929439245082622730463784158449361395568039206290602926691369486775622249813993725267116273353610637233345708977) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-61322999931 : Int) * 1099511627776 - (-122645999863 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS002G036082P05AtanUp - q11EdgeS002G036082P05AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-17175377936047620824523350189187737208161956650986929439245082622730463784158449361395568039206290602926691369486775622249813993725267116273353610637233345708977 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-17175377935907001661074366319125153160945923474744483835908738997240013058912124491420431696847971414514196373645881218137450232396941662208880069825611504731057 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS002G036082P05AtanDown * q11EdgeS002G036082P05AtanH0) + (((-q11EdgeS002G036082P05AtanDown) * q11EdgeS002G036082P05AtanP6) / (13 : Rat))) + (q11EdgeS002G036082P05AtanUp - q11EdgeS002G036082P05AtanDown)) = N3.frac (-17175377935907001661074366319125153160945923474744483835908738997240013058912124491420431696847971414514196373645881218137450232396941662208880069825611504731057) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS002G036082P05AtanSeries.lo = N3.frac (-17175377936057466086574615584197478629411607934169837831616978468298762271483446353324859323087124797958956860839032106185760020740935315391371238271760942578767) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9d3bd52c08aeba88
  have hBridge53 : q11EdgeS002G036082P05AtanSeries.hi = N3.frac (-17175377935907001661074366319125153160945923474744483835908738997240013058912124491420431696847971414514196373645881218137450232396941662208880069825611504731057) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_44b5467ffae0ce67
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-17175377936057466086574615584197478629411607934169837831616978468298762271483446353324859323087124797958956860839032106185760020740935315391371238271760942578767 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-17175377936057466086574615584197478629411607934169837831616978468298762271483446353324859323087124797958956860839032106185760020740935315391371238271760942578767 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS002G036082P05AtanDown * q11EdgeS002G036082P05AtanH0) - (((-q11EdgeS002G036082P05AtanDown) * q11EdgeS002G036082P05AtanP6) / (13 : Rat))) = q11EdgeS002G036082P05AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-17175377935907001661074366319125153160945923474744483835908738997240013058912124491420431696847971414514196373645881218137450232396941662208880069825611504731057 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-17175377935907001661074366319125153160945923474744483835908738997240013058912124491420431696847971414514196373645881218137450232396941662208880069825611504731057 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS002G036082P05AtanDown * q11EdgeS002G036082P05AtanH0) + (((-q11EdgeS002G036082P05AtanDown) * q11EdgeS002G036082P05AtanP6) / (13 : Rat))) + (q11EdgeS002G036082P05AtanUp - q11EdgeS002G036082P05AtanDown)) = q11EdgeS002G036082P05AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_ff1d965a81e5884e : q11EdgeS002G036082P05AtanShifted.lo = N3.frac (1974235765193640675844666459722331264311454393203320619900352181850416591280783172149027085894849748584630137265133544040060368456039298720241551859258369911280893488325159649) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G036082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_bdeead5fc934d380 : q11EdgeS002G036082P05AtanShifted.hi = N3.frac (1974235765207990081687397370564550500978805560969889314318319137431481235592449228631670253289039659503115891870116502688480902655813364542153681108411189932743085747577066783) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G036082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G036082P05AtanShifted_exact : atanS q11EdgeS002G036082P05AtanReduced = q11EdgeS002G036082P05AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G036082P05AtanReduced q11EdgeS002G036082P05AtanRatio q11EdgeS002G036082P05AtanIndex q11EdgeS002G036082P05AtanSeries q11EdgeS002G036082P05AtanShifted
    q11EdgeS002G036082P05AtanIndex_exact q11EdgeS002G036082P05AtanRatio_exact q11EdgeS002G036082P05AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS002G036082P05AtanSeries.lo = N3.frac (-17175377936057466086574615584197478629411607934169837831616978468298762271483446353324859323087124797958956860839032106185760020740935315391371238271760942578767) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9d3bd52c08aeba88
  have hBridge9 : q11EdgeS002G036082P05AtanSeries.hi = N3.frac (-17175377935907001661074366319125153160945923474744483835908738997240013058912124491420431696847971414514196373645881218137450232396941662208880069825611504731057) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_44b5467ffae0ce67
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-17175377936057466086574615584197478629411607934169837831616978468298762271483446353324859323087124797958956860839032106185760020740935315391371238271760942578767 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (1974235765193640675844666459722331264311454393203320619900352181850416591280783172149027085894849748584630137265133544040060368456039298720241551859258369911280893488325159649 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS002G036082P05AtanSeries.lo) = N3.frac (1974235765193640675844666459722331264311454393203320619900352181850416591280783172149027085894849748584630137265133544040060368456039298720241551859258369911280893488325159649) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-17175377935907001661074366319125153160945923474744483835908738997240013058912124491420431696847971414514196373645881218137450232396941662208880069825611504731057 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (1974235765207990081687397370564550500978805560969889314318319137431481235592449228631670253289039659503115891870116502688480902655813364542153681108411189932743085747577066783 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS002G036082P05AtanSeries.hi) = N3.frac (1974235765207990081687397370564550500978805560969889314318319137431481235592449228631670253289039659503115891870116502688480902655813364542153681108411189932743085747577066783) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS002G036082P05AtanShifted.lo = N3.frac (1974235765193640675844666459722331264311454393203320619900352181850416591280783172149027085894849748584630137265133544040060368456039298720241551859258369911280893488325159649) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ff1d965a81e5884e
  have hBridge21 : q11EdgeS002G036082P05AtanShifted.hi = N3.frac (1974235765207990081687397370564550500978805560969889314318319137431481235592449228631670253289039659503115891870116502688480902655813364542153681108411189932743085747577066783) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bdeead5fc934d380
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (1974235765193640675844666459722331264311454393203320619900352181850416591280783172149027085894849748584630137265133544040060368456039298720241551859258369911280893488325159649 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (1974235765193640675844666459722331264311454393203320619900352181850416591280783172149027085894849748584630137265133544040060368456039298720241551859258369911280893488325159649 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS002G036082P05AtanSeries.lo) = q11EdgeS002G036082P05AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (1974235765207990081687397370564550500978805560969889314318319137431481235592449228631670253289039659503115891870116502688480902655813364542153681108411189932743085747577066783 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (1974235765207990081687397370564550500978805560969889314318319137431481235592449228631670253289039659503115891870116502688480902655813364542153681108411189932743085747577066783 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS002G036082P05AtanSeries.hi) = q11EdgeS002G036082P05AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS002G036082P05AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_df95d945356a90c0 : q11EdgeS002G036082P05AtanPositive.lo = N3.frac (21187137213252506848285571257300847955950627252962037243569463189241135918592252423976935694410847691983560934127736591721748312803918730864950090870203754210741833984568945377) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G036082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_776efb15f14e8878 : q11EdgeS002G036082P05AtanPositive.hi = N3.frac (21187137213266856254202027108109408047885350485675405539893229465304205489625055910297524035234561885564405139387129726749599692346955768386167315779911277997247618006452573471) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G036082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G036082P05AtanPositive_exact : atanP q11EdgeS002G036082P05AtanMagnitude = q11EdgeS002G036082P05AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G036082P05AtanMagnitude q11EdgeS002G036082P05AtanReduced q11EdgeS002G036082P05AtanShifted q11EdgeS002G036082P05AtanPositive
    q11EdgeS002G036082P05AtanReduced_exact q11EdgeS002G036082P05AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G036082P05AtanMagnitude = N3.frac (3807927063325039028237) (512919644475000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (512919644475000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 512919644474999999999 rfl
  have hInt7 : (1 : Int) * 512919644475000000000 < (3807927063325039028237 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3295007418850039028236 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G036082P05AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G036082P05AtanShifted.lo = N3.frac (1974235765193640675844666459722331264311454393203320619900352181850416591280783172149027085894849748584630137265133544040060368456039298720241551859258369911280893488325159649) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ff1d965a81e5884e
  have hBridge24 : q11EdgeS002G036082P05AtanShifted.hi = N3.frac (1974235765207990081687397370564550500978805560969889314318319137431481235592449228631670253289039659503115891870116502688480902655813364542153681108411189932743085747577066783) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bdeead5fc934d380
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (1974235765207990081687397370564550500978805560969889314318319137431481235592449228631670253289039659503115891870116502688480902655813364542153681108411189932743085747577066783 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (21187137213252506848285571257300847955950627252962037243569463189241135918592252423976935694410847691983560934127736591721748312803918730864950090870203754210741833984568945377 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G036082P05AtanShifted.hi) = N3.frac (21187137213252506848285571257300847955950627252962037243569463189241135918592252423976935694410847691983560934127736591721748312803918730864950090870203754210741833984568945377) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (1974235765193640675844666459722331264311454393203320619900352181850416591280783172149027085894849748584630137265133544040060368456039298720241551859258369911280893488325159649 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (21187137213266856254202027108109408047885350485675405539893229465304205489625055910297524035234561885564405139387129726749599692346955768386167315779911277997247618006452573471 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G036082P05AtanShifted.lo) = N3.frac (21187137213266856254202027108109408047885350485675405539893229465304205489625055910297524035234561885564405139387129726749599692346955768386167315779911277997247618006452573471) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G036082P05AtanPositive.lo = N3.frac (21187137213252506848285571257300847955950627252962037243569463189241135918592252423976935694410847691983560934127736591721748312803918730864950090870203754210741833984568945377) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_df95d945356a90c0
  have hBridge46 : q11EdgeS002G036082P05AtanPositive.hi = N3.frac (21187137213266856254202027108109408047885350485675405539893229465304205489625055910297524035234561885564405139387129726749599692346955768386167315779911277997247618006452573471) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_776efb15f14e8878
  have hInt47 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (21187137213252506848285571257300847955950627252962037243569463189241135918592252423976935694410847691983560934127736591721748312803918730864950090870203754210741833984568945377 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (21187137213252506848285571257300847955950627252962037243569463189241135918592252423976935694410847691983560934127736591721748312803918730864950090870203754210741833984568945377 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G036082P05AtanShifted.hi) = q11EdgeS002G036082P05AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (21187137213266856254202027108109408047885350485675405539893229465304205489625055910297524035234561885564405139387129726749599692346955768386167315779911277997247618006452573471 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (21187137213266856254202027108109408047885350485675405539893229465304205489625055910297524035234561885564405139387129726749599692346955768386167315779911277997247618006452573471 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G036082P05AtanShifted.lo) = q11EdgeS002G036082P05AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G036082P05AtanValue_exact : atanI q11EdgeS002G036082P05AtanArgument = q11EdgeS002G036082P05AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G036082P05AtanArgument q11EdgeS002G036082P05AtanMagnitude q11EdgeS002G036082P05AtanPositive q11EdgeS002G036082P05AtanValue
    q11EdgeS002G036082P05AtanMagnitude_exact q11EdgeS002G036082P05AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G036082P05AtanArgument = N3.frac (3807927063325039028237) (512919644475000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (512919644475000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 512919644474999999999 rfl
  have hInt7 : (0 : Int) * 512919644475000000000 ≤ (3807927063325039028237 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3807927063325039028237 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G036082P05AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G036082P05AtanPositive.lo = N3.frac (21187137213252506848285571257300847955950627252962037243569463189241135918592252423976935694410847691983560934127736591721748312803918730864950090870203754210741833984568945377) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_df95d945356a90c0
  have hBridge10 : q11EdgeS002G036082P05AtanPositive.hi = N3.frac (21187137213266856254202027108109408047885350485675405539893229465304205489625055910297524035234561885564405139387129726749599692346955768386167315779911277997247618006452573471) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_776efb15f14e8878
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1579893027779 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (21187137213252506848285571257300847955950627252962037243569463189241135918592252423976935694410847691983560934127736591721748312803918730864950090870203754210741833984568945377 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 7276208887681472544363138011327081297410214839629294641558213356552443701856705361456547227172511693026983188074547184217316481911084880606226768267658460872957197164899991552 rfl
  have hInt13 : (21187137213252506848285571257300847955950627252962037243569463189241135918592252423976935694410847691983560934127736591721748312803918730864950090870203754210741833984568945377 : Int) * 1099511627776 < ((1579893027779 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 7468779105586698509111274978032839083749649256771690702669272611036590984048151171015142903709523582859185880578047155643702650199855872402491584258685731127042802835100008447 rfl
  have hBridge14 : (rdn q11EdgeS002G036082P05AtanPositive.lo) = N3.frac (1579893027779) 1099511627776 := root129_rdn_cert (1579893027779 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1579893027781 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (21187137213266856254202027108109408047885350485675405539893229465304205489625055910297524035234561885564405139387129726749599692346955768386167315779911277997247618006452573471 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 8308559551234239078247637459826911652970779469964484206410136274375227753029684430073922742559658794153220327814586261528137521410483224959522518316527962013317128443444330495 rfl
  have hInt17 : (21187137213266856254202027108109408047885350485675405539893229465304205489625055910297524035234561885564405139387129726749599692346955768386167315779911277997247618006452573471 : Int) * 1099511627776 ≤ (1579893027781 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 6436428442033931975226775529533008728189084626436501137817349693213806932875172102397767388322376481732948740838008078332881610700457528049195834209816229986682871556555669504 rfl
  have hBridge18 : (rup q11EdgeS002G036082P05AtanPositive.hi) = N3.frac (1579893027781) 1099511627776 := root129_rup_cert (1579893027781 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G036082P05AtanValue.lo = N3.frac (1579893027779) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G036082P05AtanValue.hi = N3.frac (1579893027781) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1579893027779 : Int) * 1099511627776 = (1579893027779 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G036082P05AtanPositive.lo) = q11EdgeS002G036082P05AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1579893027781 : Int) * 1099511627776 = (1579893027781 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G036082P05AtanPositive.hi) = q11EdgeS002G036082P05AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G036082P05 : EV := ⟨⟨((-639080942017 : Rat) / 1099511627776), ((-319540471007 : Rat) / 549755813888)⟩, ⟨((927525626039 : Rat) / 2199023255552), ((927525626041 : Rat) / 2199023255552)⟩, ⟨((1579893027779 : Rat) / 1099511627776), ((1579893027781 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS002G036082P05AtU_exact : edge q11EdgeS002G036082P05U q11EdgeS002G036082Y = q11EdgeS002G036082P05 := by
  refine q11Edge082_exact q11EdgeS002G036082P05U q11EdgeS002G036082Y q11EdgeS002G036082P05LogArgument q11EdgeS002G036082P05AtanArgument q11EdgeS002G036082P05LogValue q11EdgeS002G036082P05AtanValue q11EdgeS002G036082P05
    q11EdgeS002G036082P05LogArgument_exact q11EdgeS002G036082P05AtanArgument_exact q11EdgeS002G036082P05LogValue_exact q11EdgeS002G036082P05AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G036082P05U = N3.frac (3807927063325039028237) (2520067242172221002500) := rfl
  have hBridge5 : q11EdgeS002G036082Y = N3.frac (205167857790000000) (1008026896868888401) := rfl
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
  have hInt17 : 0 < (2520067242172221002500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2520067242172221002499 rfl
  have hInt18 : (0 : Int) * 2520067242172221002500 ≤ (3807927063325039028237 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3807927063325039028237 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G036082P05U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1008026896868888401 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1008026896868888400 rfl
  have hInt22 : (0 : Int) * 1008026896868888401 ≤ (205167857790000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 205167857790000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G036082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G036082P05LogValue.lo = N3.frac (927525626039) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G036082P05LogValue.hi = N3.frac (927525626041) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (927525626039 : Int) * (2199023255552 : Int) = (927525626039 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G036082P05LogValue.lo) = N3.frac (927525626039) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (927525626041 : Int) * (2199023255552 : Int) = (927525626041 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G036082P05LogValue.hi) = N3.frac (927525626041) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G036082P05AtanValue.lo = N3.frac (1579893027779) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G036082P05AtanValue.hi = N3.frac (1579893027781) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((927525626039 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1271497629513 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G036082P05LogValue.lo) - (1 : Rat)) = N3.frac (-1271497629513) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (2520067242172221002500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5541686471091507817175979130880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3807927063325039028237 : Int) * (-1271497629513 : Int) * (5541686471091507817175979130880000 : Int) = (-4841770234376186564221554571558581 : Int) * 2520067242172221002500 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G036082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G036082P05LogValue.lo) - (1 : Rat))) = N3.frac (-4841770234376186564221554571558581) (5541686471091507817175979130880000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1008026896868888401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8658885111080480964337467392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (205167857790000000 : Int) * (1579893027779 : Int) * (8658885111080480964337467392 : Int) = (2532369281615424933971953125 : Int) * 1008026896868888401 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G036082Y * q11EdgeS002G036082P05AtanValue.lo) = N3.frac (2532369281615424933971953125) (8658885111080480964337467392) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (5541686471091507817175979130880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8658885111080480964337467392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (5541686471091507817175979130880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-4841770234376186564221554571558581 : Int) * 8658885111080480964337467392 + (2532369281615424933971953125 : Int) * 5541686471091507817175979130880000) * (5541686471091507817175979130880000 : Int) = (-3221053894142314606479504571558581 : Int) * 5541686471091507817175979130880000 * 8658885111080480964337467392 := rfl
  have hBridge57 : ((q11EdgeS002G036082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G036082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS002G036082Y * q11EdgeS002G036082P05AtanValue.lo)) = N3.frac (-3221053894142314606479504571558581) (5541686471091507817175979130880000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((927525626041 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1271497629511 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G036082P05LogValue.hi) - (1 : Rat)) = N3.frac (-1271497629511) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (2520067242172221002500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (5541686471091507817175979130880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (3807927063325039028237 : Int) * (-1271497629511 : Int) * (5541686471091507817175979130880000 : Int) = (-4841770234368570710094904493502107 : Int) * 2520067242172221002500 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS002G036082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G036082P05LogValue.hi) - (1 : Rat))) = N3.frac (-4841770234368570710094904493502107) (5541686471091507817175979130880000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1008026896868888401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8658885111080480964337467392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (205167857790000000 : Int) * (1579893027781 : Int) * (8658885111080480964337467392 : Int) = (2532369281618630681749921875 : Int) * 1008026896868888401 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS002G036082Y * q11EdgeS002G036082P05AtanValue.hi) = N3.frac (2532369281618630681749921875) (8658885111080480964337467392) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (5541686471091507817175979130880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8658885111080480964337467392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (5541686471091507817175979130880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-4841770234368570710094904493502107 : Int) * 8658885111080480964337467392 + (2532369281618630681749921875 : Int) * 5541686471091507817175979130880000) * (5541686471091507817175979130880000 : Int) = (-3221053894132647073774954493502107 : Int) * 5541686471091507817175979130880000 * 8658885111080480964337467392 := rfl
  have hBridge77 : ((q11EdgeS002G036082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G036082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS002G036082Y * q11EdgeS002G036082P05AtanValue.hi)) = N3.frac (-3221053894132647073774954493502107) (5541686471091507817175979130880000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (5541686471091507817175979130880000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-639080942017 : Int) * 5541686471091507817175979130880000 ≤ (-3221053894142314606479504571558581 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5385329639163207370714465534214144 rfl
  have hInt80 : (-3221053894142314606479504571558581 : Int) * 1099511627776 < ((-639080942017 : Int)+1) * 5541686471091507817175979130880000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 156356831928300446461513596665855 rfl
  have hBridge81 : (rdn ((q11EdgeS002G036082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G036082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS002G036082Y * q11EdgeS002G036082P05AtanValue.lo))) = N3.frac (-639080942017) 1099511627776 := root129_rdn_cert (-639080942017 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (5541686471091507817175979130880000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-639080942014 : Int)-1) * 5541686471091507817175979130880000 < (-3221053894132647073774954493502107 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4931521317537763741944093467475967 rfl
  have hInt84 : (-3221053894132647073774954493502107 : Int) * 1099511627776 ≤ (-639080942014 : Int) * 5541686471091507817175979130880000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 610165153553744075231885663404032 rfl
  have hBridge85 : (rup ((q11EdgeS002G036082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G036082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS002G036082Y * q11EdgeS002G036082P05AtanValue.hi))) = N3.frac (-639080942014) 1099511627776 := root129_rup_cert (-639080942014 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G036082P05.g.lo = N3.frac (-639080942017) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-639080942017 : Int) * 1099511627776 = (-639080942017 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G036082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G036082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS002G036082Y * q11EdgeS002G036082P05AtanValue.lo))) = q11EdgeS002G036082P05.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G036082P05.g.hi = N3.frac (-319540471007) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-639080942014 : Int) * 549755813888 = (-319540471007 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G036082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G036082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS002G036082Y * q11EdgeS002G036082P05AtanValue.hi))) = q11EdgeS002G036082P05.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G036082P05.l.lo = N3.frac (927525626039) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (927525626039 : Int) * 2199023255552 = (927525626039 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G036082P05LogValue.lo) = q11EdgeS002G036082P05.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G036082P05.l.hi = N3.frac (927525626041) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (927525626041 : Int) * 2199023255552 = (927525626041 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G036082P05LogValue.hi) = q11EdgeS002G036082P05.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G036082P05.a.lo = N3.frac (1579893027779) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1579893027779 : Int) * 1099511627776 = (1579893027779 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G036082P05AtanValue.lo = q11EdgeS002G036082P05.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G036082P05.a.hi = N3.frac (1579893027781) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1579893027781 : Int) * 1099511627776 = (1579893027781 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS002G036082P05AtanValue.hi = q11EdgeS002G036082P05.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G036082P05_exact : edge (q11EdgeS002G036082X - pinnedEdge 5) q11EdgeS002G036082Y = q11EdgeS002G036082P05 := by
  rw [q11EdgeS002G036082P05U_exact]
  exact q11EdgeS002G036082P05AtU_exact

end Li2Lean.P0.Q11Data
end
