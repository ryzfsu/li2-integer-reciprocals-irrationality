/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G000.Coordinates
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
def q11EdgeS001G000082P04U : Rat := ((2069413528459472737691 : Rat) / 1251206922395609045000)
def q11EdgeS001G000082P04LogArgument : Rat := ((4290383878939601723566641964377262492011481 : Rat) / 1565518762650691635176125496485812025000000)
def q11EdgeS001G000082P04AtanArgument : Rat := ((2069413528459472737691 : Rat) / 88946765925000000000)
theorem q11EdgeS001G000082P04U_exact : q11EdgeS001G000082X - pinnedEdge 4 = q11EdgeS001G000082P04U := by
  have hBridge1 : q11EdgeS001G000082X = N3.frac (3007818720256179521441) (1251206922395609045000) := rfl
  have hBridge2 : pinnedEdge 4 = N3.frac (24) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1251206922395609045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1251206922395609045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3007818720256179521441 : Int) * 32 - (24 : Int) * 1251206922395609045000) * (1251206922395609045000 : Int) = (2069413528459472737691 : Int) * 1251206922395609045000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G000082X - pinnedEdge 4) = N3.frac (2069413528459472737691) (1251206922395609045000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G000082P04U = N3.frac (2069413528459472737691) (1251206922395609045000) := rfl
  have hInt9 : (1251206922395609045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1251206922395609045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2069413528459472737691 : Int) * 1251206922395609045000 = (2069413528459472737691 : Int) * 1251206922395609045000 := rfl
  have hBridge12 : (q11EdgeS001G000082X - pinnedEdge 4) = q11EdgeS001G000082P04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G000082P04LogArgument_exact : q11EdgeS001G000082P04U ^ 2 + q11EdgeS001G000082Y ^ 2 = q11EdgeS001G000082P04LogArgument := by
  have hBridge1 : q11EdgeS001G000082P04U = N3.frac (2069413528459472737691) (1251206922395609045000) := rfl
  have hInt2 : (1251206922395609045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1251206922395609045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1565518762650691635176125496485812025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2069413528459472737691 : Int) * (2069413528459472737691 : Int) * (1565518762650691635176125496485812025000000 : Int) = (4282472351771084982461016964377262492011481 : Int) * 1251206922395609045000 * 1251206922395609045000 := rfl
  have hBridge6 : (q11EdgeS001G000082P04U * q11EdgeS001G000082P04U) = N3.frac (4282472351771084982461016964377262492011481) (1565518762650691635176125496485812025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G000082P04U ^ 2) = (q11EdgeS001G000082P04U * q11EdgeS001G000082P04U) := pow_two q11EdgeS001G000082P04U
  have hBridge8 : (q11EdgeS001G000082P04U ^ 2) = N3.frac (4282472351771084982461016964377262492011481) (1565518762650691635176125496485812025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G000082Y = N3.frac (17789353185000000) (250241384479121809) := rfl
  have hInt10 : (250241384479121809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (250241384479121809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (62620750506027665407045019859432481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (17789353185000000 : Int) * (17789353185000000 : Int) * (62620750506027665407045019859432481 : Int) = (316461086740669644225000000000000 : Int) * 250241384479121809 * 250241384479121809 := rfl
  have hBridge14 : (q11EdgeS001G000082Y * q11EdgeS001G000082Y) = N3.frac (316461086740669644225000000000000) (62620750506027665407045019859432481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G000082Y ^ 2) = (q11EdgeS001G000082Y * q11EdgeS001G000082Y) := pow_two q11EdgeS001G000082Y
  have hBridge16 : (q11EdgeS001G000082Y ^ 2) = N3.frac (316461086740669644225000000000000) (62620750506027665407045019859432481) := hBridge15.trans hBridge14
  have hInt17 : (1565518762650691635176125496485812025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (62620750506027665407045019859432481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1565518762650691635176125496485812025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((4282472351771084982461016964377262492011481 : Int) * 62620750506027665407045019859432481 + (316461086740669644225000000000000 : Int) * 1565518762650691635176125496485812025000000) * (1565518762650691635176125496485812025000000 : Int) = (4290383878939601723566641964377262492011481 : Int) * 1565518762650691635176125496485812025000000 * 62620750506027665407045019859432481 := rfl
  have hBridge21 : ((q11EdgeS001G000082P04U ^ 2) + (q11EdgeS001G000082Y ^ 2)) = N3.frac (4290383878939601723566641964377262492011481) (1565518762650691635176125496485812025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G000082P04LogArgument = N3.frac (4290383878939601723566641964377262492011481) (1565518762650691635176125496485812025000000) := rfl
  have hInt23 : (1565518762650691635176125496485812025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1565518762650691635176125496485812025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4290383878939601723566641964377262492011481 : Int) * 1565518762650691635176125496485812025000000 = (4290383878939601723566641964377262492011481 : Int) * 1565518762650691635176125496485812025000000 := rfl
  have hBridge26 : ((q11EdgeS001G000082P04U ^ 2) + (q11EdgeS001G000082Y ^ 2)) = q11EdgeS001G000082P04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G000082P04AtanArgument_exact : q11EdgeS001G000082P04U / q11EdgeS001G000082Y = q11EdgeS001G000082P04AtanArgument := by
  have hBridge1 : q11EdgeS001G000082P04U = N3.frac (2069413528459472737691) (1251206922395609045000) := rfl
  have hBridge2 : q11EdgeS001G000082Y = N3.frac (17789353185000000) (250241384479121809) := rfl
  have hInt3 : (1251206922395609045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250241384479121809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (88946765925000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (17789353185000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2069413528459472737691 : Int) * 250241384479121809 * (88946765925000000000 : Int) = (2069413528459472737691 : Int) * 1251206922395609045000 * (17789353185000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G000082P04U / q11EdgeS001G000082Y) = N3.frac (2069413528459472737691) (88946765925000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G000082P04AtanArgument = N3.frac (2069413528459472737691) (88946765925000000000) := rfl
  have hInt10 : (88946765925000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (88946765925000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2069413528459472737691 : Int) * 88946765925000000000 = (2069413528459472737691 : Int) * 88946765925000000000 := rfl
  have hBridge13 : (q11EdgeS001G000082P04U / q11EdgeS001G000082Y) = q11EdgeS001G000082P04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G000082P04LogK : Int := 2
def q11EdgeS001G000082P04LogDown : Rat := ((753316899653 : Rat) / 1099511627776)
def q11EdgeS001G000082P04LogUp : Rat := ((376658449827 : Rat) / 549755813888)
def q11EdgeS001G000082P04LogY : Rat := ((-346194728123 : Rat) / 1852828527429)
theorem q11EdgeS001G000082P04LogK_exact : logRed q11EdgeS001G000082P04LogArgument = q11EdgeS001G000082P04LogK := by
  have hBridge1 : q11EdgeS001G000082P04LogArgument = N3.frac (4290383878939601723566641964377262492011481) (1565518762650691635176125496485812025000000) := rfl
  have hInt2 : (1565518762650691635176125496485812025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (761206966985304613989338012949595260346921 : Int) * 4290383878939601723566641964377262492011481 + (-2086126450608987032771357256855702852261087 : Int) * 1565518762650691635176125496485812025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G000082P04LogArgument.num = (4290383878939601723566641964377262492011481 : Int) ∧ q11EdgeS001G000082P04LogArgument.den = (1565518762650691635176125496485812025000000 : Nat) := N3.canonical hInt2 (761206966985304613989338012949595260346921) (-2086126450608987032771357256855702852261087) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 141 ≤ 4290383878939601723566641964377262492011481 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (4290383878939601723566641964377262492011481 : Nat) < 2 ^ (141 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 4290383878939601723566641964377262492011481 = 141 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1565518762650691635176125496485812025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1565518762650691635176125496485812025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1565518762650691635176125496485812025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (1565518762650691635176125496485812025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3131037525301383270352250992971624050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4290383878939601723566641964377262492011481 : Int) * 1 * (3131037525301383270352250992971624050000000 : Int) = (4290383878939601723566641964377262492011481 : Int) * 1565518762650691635176125496485812025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS001G000082P04LogArgument / pow2z (1 : Int)) = N3.frac (4290383878939601723566641964377262492011481) (3131037525301383270352250992971624050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (3131037525301383270352250992971624050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3131037525301383270352250992971624049999999 rfl
  have hInt41 : (4 : Int) * 3131037525301383270352250992971624050000000 < (4290383878939601723566641964377262492011481 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 347001535613272089290921921245291276034442 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS001G000082P04LogArgument / pow2z (1 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (141 : Int) - 140 = 1 := rfl
  have he : (Nat.log2 q11EdgeS001G000082P04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G000082P04LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 4290383878939601723566641964377262492011481 : Int) - (Nat.log2 1565518762650691635176125496485812025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS001G000082P04LogArgument (1) he hBridge42
theorem q11EdgeS001G000082P04LogDown_exact : rdn (q11EdgeS001G000082P04LogArgument / pow2z q11EdgeS001G000082P04LogK) = q11EdgeS001G000082P04LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G000082P04LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G000082P04LogK]
  have hBridge8 : pow2z q11EdgeS001G000082P04LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G000082P04LogArgument = N3.frac (4290383878939601723566641964377262492011481) (1565518762650691635176125496485812025000000) := rfl
  have hInt10 : (1565518762650691635176125496485812025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6262075050602766540704501985943248100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4290383878939601723566641964377262492011481 : Int) * 1 * (6262075050602766540704501985943248100000000 : Int) = (4290383878939601723566641964377262492011481 : Int) * 1565518762650691635176125496485812025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G000082P04LogArgument / pow2z q11EdgeS001G000082P04LogK) = N3.frac (4290383878939601723566641964377262492011481) (6262075050602766540704501985943248100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6262075050602766540704501985943248100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (753316899653 : Int) * 6262075050602766540704501985943248100000000 ≤ (4290383878939601723566641964377262492011481 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2311236559814424196485043253790761490496256 rfl
  have hInt18 : (4290383878939601723566641964377262492011481 : Int) * 1099511627776 < ((753316899653 : Int)+1) * 6262075050602766540704501985943248100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3950838490788342344219458732152486609503743 rfl
  have hBridge19 : (rdn (q11EdgeS001G000082P04LogArgument / pow2z q11EdgeS001G000082P04LogK)) = N3.frac (753316899653) 1099511627776 := root129_rdn_cert (753316899653 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G000082P04LogDown = N3.frac (753316899653) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (753316899653 : Int) * 1099511627776 = (753316899653 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G000082P04LogArgument / pow2z q11EdgeS001G000082P04LogK)) = q11EdgeS001G000082P04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G000082P04LogUp_exact : rup (q11EdgeS001G000082P04LogArgument / pow2z q11EdgeS001G000082P04LogK) = q11EdgeS001G000082P04LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G000082P04LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G000082P04LogK]
  have hBridge8 : pow2z q11EdgeS001G000082P04LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G000082P04LogArgument = N3.frac (4290383878939601723566641964377262492011481) (1565518762650691635176125496485812025000000) := rfl
  have hInt10 : (1565518762650691635176125496485812025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6262075050602766540704501985943248100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4290383878939601723566641964377262492011481 : Int) * 1 * (6262075050602766540704501985943248100000000 : Int) = (4290383878939601723566641964377262492011481 : Int) * 1565518762650691635176125496485812025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G000082P04LogArgument / pow2z q11EdgeS001G000082P04LogK) = N3.frac (4290383878939601723566641964377262492011481) (6262075050602766540704501985943248100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6262075050602766540704501985943248100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((753316899654 : Int)-1) * 6262075050602766540704501985943248100000000 < (4290383878939601723566641964377262492011481 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2311236559814424196485043253790761490496255 rfl
  have hInt18 : (4290383878939601723566641964377262492011481 : Int) * 1099511627776 ≤ (753316899654 : Int) * 6262075050602766540704501985943248100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3950838490788342344219458732152486609503744 rfl
  have hBridge19 : (rup (q11EdgeS001G000082P04LogArgument / pow2z q11EdgeS001G000082P04LogK)) = N3.frac (753316899654) 1099511627776 := root129_rup_cert (753316899654 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G000082P04LogUp = N3.frac (376658449827) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (753316899654 : Int) * 549755813888 = (376658449827 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G000082P04LogArgument / pow2z q11EdgeS001G000082P04LogK)) = q11EdgeS001G000082P04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G000082P04LogY_exact : logCoordinate q11EdgeS001G000082P04LogDown = q11EdgeS001G000082P04LogY := by
  have hBridge1 : q11EdgeS001G000082P04LogDown = N3.frac (753316899653) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((753316899653 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-346194728123 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G000082P04LogDown - (1 : Rat)) = N3.frac (-346194728123) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((753316899653 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1852828527429 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G000082P04LogDown + (1 : Rat)) = N3.frac (1852828527429) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1852828527429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1852828527429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-346194728123 : Int) * 1099511627776 * (1852828527429 : Int) = (-346194728123 : Int) * 1099511627776 * (1852828527429 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G000082P04LogDown - (1 : Rat)) / (q11EdgeS001G000082P04LogDown + (1 : Rat))) = N3.frac (-346194728123) (1852828527429) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G000082P04LogDown = ((q11EdgeS001G000082P04LogDown - (1 : Rat)) / (q11EdgeS001G000082P04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G000082P04LogDown = N3.frac (-346194728123) (1852828527429) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G000082P04LogY = N3.frac (-346194728123) (1852828527429) := rfl
  have hInt23 : (1852828527429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1852828527429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-346194728123 : Int) * 1852828527429 = (-346194728123 : Int) * 1852828527429 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G000082P04LogDown = q11EdgeS001G000082P04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G000082P04LogH0 : Rat := ((185756976404744956976704851679507564712052580398457422154364560311096386950575409559929016796023114895384844473222047762352812 : Rat) / 183574780450374546658984884171162183637009199576581780242875855149316645059568750339788003973446943478129120427533730703387385)
def q11EdgeS001G000082P04LogH1 : Rat := ((18207605960488110949183865502206696330311416724942533348966038533102732536163222612755684722076382763 : Rat) / 53473986229955269884918383690268795975158623528497855556733643022523605322305063591979678260206917985)
def q11EdgeS001G000082P04LogH2 : Rat := ((3195171967900984861008787695082807013478767666457977651422295401775609444192 : Rat) / 15576579725745283667528041919922168960169611367011637919421590192187845784585)
def q11EdgeS001G000082P04LogH3 : Rat := ((133259068043536305284218695073336539044405827533895 : Rat) / 907468670501252707697605048919186802424578680029437)
def q11EdgeS001G000082P04LogH4 : Rat := ((4315707353402589293642068 : Rat) / 37762709072601882658850451)
def q11EdgeS001G000082P04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G000082P04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G000082P04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G000082P04LogP1 : Rat := ((119850789780157887103129 : Rat) / 3432973552054716605350041)
def q11EdgeS001G000082P04LogP2 : Rat := ((14364211810927598236412198846780574467481590641 : Rat) / 11785307409107178022046818817132296135384138701681)
def q11EdgeS001G000082P04LogP3 : Rat := ((1721562130109144606824095910964961751652046865365087579138444528215689 : Rat) / 40458648638299438097475433558239399896544445109121137453043091408280118921)
def q11EdgeS001G000082P04LogP4 : Rat := ((206330580949191911185674995894182838031246748685567701608166667428213369377053456239498790881 : Rat) / 138893470727156545155632165429269599935476944229864559887619852006554819018974191147999164312225761)
def q11EdgeS001G000082P04LogP5 : Rat := ((24728883082559449546103756026306655722510964645341887284132315362039693883963581909037650327974343630299099251766649 : Rat) / 476817611559414406906454244600421256200023895004108520111365857530692584570308442441007802528433619423712001110477222606201)
def q11EdgeS001G000082P04LogP6 : Rat := ((2963776167825935343616118728809046300781355371642921975800789625627577236303318880675931460179353577862936108813263061046726707646105744721 : Rat) / 1636902249637368976593269185513263687853614836260406046275192927001868983197687965044557931074536540702595897304845945080721660327505128145902204241)
theorem q11EdgeS001G000082P04LogH6_exact : hsum (q11EdgeS001G000082P04LogY ^ 2) 6 0 = q11EdgeS001G000082P04LogH6 := by
  have hBridge1 : q11EdgeS001G000082P04LogY = N3.frac (-346194728123) (1852828527429) := rfl
  have hInt2 : (1852828527429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1852828527429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3432973552054716605350041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-346194728123 : Int) * (-346194728123 : Int) * (3432973552054716605350041 : Int) = (119850789780157887103129 : Int) * 1852828527429 * 1852828527429 := rfl
  have hBridge6 : (q11EdgeS001G000082P04LogY * q11EdgeS001G000082P04LogY) = N3.frac (119850789780157887103129) (3432973552054716605350041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G000082P04LogY ^ 2) = (q11EdgeS001G000082P04LogY * q11EdgeS001G000082P04LogY) := pow_two q11EdgeS001G000082P04LogY
  have hBridge8 : (q11EdgeS001G000082P04LogY ^ 2) = N3.frac (119850789780157887103129) (3432973552054716605350041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G000082P04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G000082P04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G000082P04LogH5_exact : hsum (q11EdgeS001G000082P04LogY ^ 2) 5 1 = q11EdgeS001G000082P04LogH5 := by
  have hBridge1 : q11EdgeS001G000082P04LogY = N3.frac (-346194728123) (1852828527429) := rfl
  have hInt2 : (1852828527429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1852828527429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3432973552054716605350041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-346194728123 : Int) * (-346194728123 : Int) * (3432973552054716605350041 : Int) = (119850789780157887103129 : Int) * 1852828527429 * 1852828527429 := rfl
  have hBridge6 : (q11EdgeS001G000082P04LogY * q11EdgeS001G000082P04LogY) = N3.frac (119850789780157887103129) (3432973552054716605350041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G000082P04LogY ^ 2) = (q11EdgeS001G000082P04LogY * q11EdgeS001G000082P04LogY) := pow_two q11EdgeS001G000082P04LogY
  have hBridge8 : (q11EdgeS001G000082P04LogY ^ 2) = N3.frac (119850789780157887103129) (3432973552054716605350041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G000082P04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G000082P04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3432973552054716605350041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (119850789780157887103129 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3432973552054716605350041 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G000082P04LogY ^ 2) * q11EdgeS001G000082P04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G000082P04LogY ^ 2) * q11EdgeS001G000082P04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G000082P04LogY ^ 2) * q11EdgeS001G000082P04LogH6)) = q11EdgeS001G000082P04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G000082P04LogY ^ 2) 5 0 q11EdgeS001G000082P04LogH6 q11EdgeS001G000082P04LogH5 q11EdgeS001G000082P04LogH6_exact hBridge32
theorem q11EdgeS001G000082P04LogH4_exact : hsum (q11EdgeS001G000082P04LogY ^ 2) 4 2 = q11EdgeS001G000082P04LogH4 := by
  have hBridge1 : q11EdgeS001G000082P04LogY = N3.frac (-346194728123) (1852828527429) := rfl
  have hInt2 : (1852828527429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1852828527429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3432973552054716605350041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-346194728123 : Int) * (-346194728123 : Int) * (3432973552054716605350041 : Int) = (119850789780157887103129 : Int) * 1852828527429 * 1852828527429 := rfl
  have hBridge6 : (q11EdgeS001G000082P04LogY * q11EdgeS001G000082P04LogY) = N3.frac (119850789780157887103129) (3432973552054716605350041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G000082P04LogY ^ 2) = (q11EdgeS001G000082P04LogY * q11EdgeS001G000082P04LogY) := pow_two q11EdgeS001G000082P04LogY
  have hBridge8 : (q11EdgeS001G000082P04LogY ^ 2) = N3.frac (119850789780157887103129) (3432973552054716605350041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G000082P04LogH4 = N3.frac (4315707353402589293642068) (37762709072601882658850451) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G000082P04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3432973552054716605350041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (37762709072601882658850451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (119850789780157887103129 : Int) * (1 : Int) * (37762709072601882658850451 : Int) = (119850789780157887103129 : Int) * 3432973552054716605350041 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G000082P04LogY ^ 2) * q11EdgeS001G000082P04LogH5) = N3.frac (119850789780157887103129) (37762709072601882658850451) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (37762709072601882658850451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (37762709072601882658850451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 37762709072601882658850451 + (119850789780157887103129 : Int) * 9) * (37762709072601882658850451 : Int) = (4315707353402589293642068 : Int) * 9 * 37762709072601882658850451 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G000082P04LogY ^ 2) * q11EdgeS001G000082P04LogH5)) = N3.frac (4315707353402589293642068) (37762709072601882658850451) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (37762709072601882658850451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (37762709072601882658850451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4315707353402589293642068 : Int) * 37762709072601882658850451 = (4315707353402589293642068 : Int) * 37762709072601882658850451 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G000082P04LogY ^ 2) * q11EdgeS001G000082P04LogH5)) = q11EdgeS001G000082P04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G000082P04LogY ^ 2) 4 1 q11EdgeS001G000082P04LogH5 q11EdgeS001G000082P04LogH4 q11EdgeS001G000082P04LogH5_exact hBridge32
theorem q11EdgeS001G000082P04LogH3_exact : hsum (q11EdgeS001G000082P04LogY ^ 2) 3 3 = q11EdgeS001G000082P04LogH3 := by
  have hBridge1 : q11EdgeS001G000082P04LogY = N3.frac (-346194728123) (1852828527429) := rfl
  have hInt2 : (1852828527429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1852828527429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3432973552054716605350041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-346194728123 : Int) * (-346194728123 : Int) * (3432973552054716605350041 : Int) = (119850789780157887103129 : Int) * 1852828527429 * 1852828527429 := rfl
  have hBridge6 : (q11EdgeS001G000082P04LogY * q11EdgeS001G000082P04LogY) = N3.frac (119850789780157887103129) (3432973552054716605350041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G000082P04LogY ^ 2) = (q11EdgeS001G000082P04LogY * q11EdgeS001G000082P04LogY) := pow_two q11EdgeS001G000082P04LogY
  have hBridge8 : (q11EdgeS001G000082P04LogY ^ 2) = N3.frac (119850789780157887103129) (3432973552054716605350041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G000082P04LogH3 = N3.frac (133259068043536305284218695073336539044405827533895) (907468670501252707697605048919186802424578680029437) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G000082P04LogH4 = N3.frac (4315707353402589293642068) (37762709072601882658850451) := rfl
  have hInt19 : (3432973552054716605350041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (37762709072601882658850451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (129638381500178958242515006988455257489225525718491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (119850789780157887103129 : Int) * (4315707353402589293642068 : Int) * (129638381500178958242515006988455257489225525718491 : Int) = (517240934765335291671955440697325936454328830772 : Int) * 3432973552054716605350041 * 37762709072601882658850451 := rfl
  have hBridge23 : ((q11EdgeS001G000082P04LogY ^ 2) * q11EdgeS001G000082P04LogH4) = N3.frac (517240934765335291671955440697325936454328830772) (129638381500178958242515006988455257489225525718491) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (129638381500178958242515006988455257489225525718491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (907468670501252707697605048919186802424578680029437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 129638381500178958242515006988455257489225525718491 + (517240934765335291671955440697325936454328830772 : Int) * 7) * (907468670501252707697605048919186802424578680029437 : Int) = (133259068043536305284218695073336539044405827533895 : Int) * 7 * 129638381500178958242515006988455257489225525718491 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G000082P04LogY ^ 2) * q11EdgeS001G000082P04LogH4)) = N3.frac (133259068043536305284218695073336539044405827533895) (907468670501252707697605048919186802424578680029437) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (907468670501252707697605048919186802424578680029437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (907468670501252707697605048919186802424578680029437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (133259068043536305284218695073336539044405827533895 : Int) * 907468670501252707697605048919186802424578680029437 = (133259068043536305284218695073336539044405827533895 : Int) * 907468670501252707697605048919186802424578680029437 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G000082P04LogY ^ 2) * q11EdgeS001G000082P04LogH4)) = q11EdgeS001G000082P04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G000082P04LogY ^ 2) 3 2 q11EdgeS001G000082P04LogH4 q11EdgeS001G000082P04LogH3 q11EdgeS001G000082P04LogH4_exact hBridge32
theorem q11EdgeS001G000082P04LogH2_exact : hsum (q11EdgeS001G000082P04LogY ^ 2) 2 4 = q11EdgeS001G000082P04LogH2 := by
  have hBridge1 : q11EdgeS001G000082P04LogY = N3.frac (-346194728123) (1852828527429) := rfl
  have hInt2 : (1852828527429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1852828527429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3432973552054716605350041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-346194728123 : Int) * (-346194728123 : Int) * (3432973552054716605350041 : Int) = (119850789780157887103129 : Int) * 1852828527429 * 1852828527429 := rfl
  have hBridge6 : (q11EdgeS001G000082P04LogY * q11EdgeS001G000082P04LogY) = N3.frac (119850789780157887103129) (3432973552054716605350041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G000082P04LogY ^ 2) = (q11EdgeS001G000082P04LogY * q11EdgeS001G000082P04LogY) := pow_two q11EdgeS001G000082P04LogY
  have hBridge8 : (q11EdgeS001G000082P04LogY ^ 2) = N3.frac (119850789780157887103129) (3432973552054716605350041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G000082P04LogH2 = N3.frac (3195171967900984861008787695082807013478767666457977651422295401775609444192) (15576579725745283667528041919922168960169611367011637919421590192187845784585) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G000082P04LogH3 = N3.frac (133259068043536305284218695073336539044405827533895) (907468670501252707697605048919186802424578680029437) := rfl
  have hInt19 : (3432973552054716605350041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (907468670501252707697605048919186802424578680029437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3115315945149056733505608383984433792033922273402327583884318038437569156917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (119850789780157887103129 : Int) * (133259068043536305284218695073336539044405827533895 : Int) * (3115315945149056733505608383984433792033922273402327583884318038437569156917 : Int) = (15971204550385625500635862219674644288969078611130013507595472667608057455 : Int) * 3432973552054716605350041 * 907468670501252707697605048919186802424578680029437 := rfl
  have hBridge23 : ((q11EdgeS001G000082P04LogY ^ 2) * q11EdgeS001G000082P04LogH3) = N3.frac (15971204550385625500635862219674644288969078611130013507595472667608057455) (3115315945149056733505608383984433792033922273402327583884318038437569156917) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3115315945149056733505608383984433792033922273402327583884318038437569156917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (15576579725745283667528041919922168960169611367011637919421590192187845784585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3115315945149056733505608383984433792033922273402327583884318038437569156917 + (15971204550385625500635862219674644288969078611130013507595472667608057455 : Int) * 5) * (15576579725745283667528041919922168960169611367011637919421590192187845784585 : Int) = (3195171967900984861008787695082807013478767666457977651422295401775609444192 : Int) * 5 * 3115315945149056733505608383984433792033922273402327583884318038437569156917 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G000082P04LogY ^ 2) * q11EdgeS001G000082P04LogH3)) = N3.frac (3195171967900984861008787695082807013478767666457977651422295401775609444192) (15576579725745283667528041919922168960169611367011637919421590192187845784585) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (15576579725745283667528041919922168960169611367011637919421590192187845784585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (15576579725745283667528041919922168960169611367011637919421590192187845784585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3195171967900984861008787695082807013478767666457977651422295401775609444192 : Int) * 15576579725745283667528041919922168960169611367011637919421590192187845784585 = (3195171967900984861008787695082807013478767666457977651422295401775609444192 : Int) * 15576579725745283667528041919922168960169611367011637919421590192187845784585 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G000082P04LogY ^ 2) * q11EdgeS001G000082P04LogH3)) = q11EdgeS001G000082P04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G000082P04LogY ^ 2) 2 3 q11EdgeS001G000082P04LogH3 q11EdgeS001G000082P04LogH2 q11EdgeS001G000082P04LogH3_exact hBridge32
theorem q11EdgeS001G000082P04LogH1_exact : hsum (q11EdgeS001G000082P04LogY ^ 2) 1 5 = q11EdgeS001G000082P04LogH1 := by
  have hBridge1 : q11EdgeS001G000082P04LogY = N3.frac (-346194728123) (1852828527429) := rfl
  have hInt2 : (1852828527429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1852828527429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3432973552054716605350041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-346194728123 : Int) * (-346194728123 : Int) * (3432973552054716605350041 : Int) = (119850789780157887103129 : Int) * 1852828527429 * 1852828527429 := rfl
  have hBridge6 : (q11EdgeS001G000082P04LogY * q11EdgeS001G000082P04LogY) = N3.frac (119850789780157887103129) (3432973552054716605350041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G000082P04LogY ^ 2) = (q11EdgeS001G000082P04LogY * q11EdgeS001G000082P04LogY) := pow_two q11EdgeS001G000082P04LogY
  have hBridge8 : (q11EdgeS001G000082P04LogY ^ 2) = N3.frac (119850789780157887103129) (3432973552054716605350041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G000082P04LogH1 = N3.frac (18207605960488110949183865502206696330311416724942533348966038533102732536163222612755684722076382763) (53473986229955269884918383690268795975158623528497855556733643022523605322305063591979678260206917985) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G000082P04LogH2 = N3.frac (3195171967900984861008787695082807013478767666457977651422295401775609444192) (15576579725745283667528041919922168960169611367011637919421590192187845784585) := rfl
  have hInt19 : (3432973552054716605350041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (15576579725745283667528041919922168960169611367011637919421590192187845784585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (53473986229955269884918383690268795975158623528497855556733643022523605322305063591979678260206917985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (119850789780157887103129 : Int) * (3195171967900984861008787695082807013478767666457977651422295401775609444192 : Int) * (53473986229955269884918383690268795975158623528497855556733643022523605322305063591979678260206917985 : Int) = (382943883836354320877737605450431005258542215443248163388157525594864095394868082095791968674076768 : Int) * 3432973552054716605350041 * 15576579725745283667528041919922168960169611367011637919421590192187845784585 := rfl
  have hBridge23 : ((q11EdgeS001G000082P04LogY ^ 2) * q11EdgeS001G000082P04LogH2) = N3.frac (382943883836354320877737605450431005258542215443248163388157525594864095394868082095791968674076768) (53473986229955269884918383690268795975158623528497855556733643022523605322305063591979678260206917985) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (53473986229955269884918383690268795975158623528497855556733643022523605322305063591979678260206917985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (53473986229955269884918383690268795975158623528497855556733643022523605322305063591979678260206917985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 53473986229955269884918383690268795975158623528497855556733643022523605322305063591979678260206917985 + (382943883836354320877737605450431005258542215443248163388157525594864095394868082095791968674076768 : Int) * 3) * (53473986229955269884918383690268795975158623528497855556733643022523605322305063591979678260206917985 : Int) = (18207605960488110949183865502206696330311416724942533348966038533102732536163222612755684722076382763 : Int) * 3 * 53473986229955269884918383690268795975158623528497855556733643022523605322305063591979678260206917985 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G000082P04LogY ^ 2) * q11EdgeS001G000082P04LogH2)) = N3.frac (18207605960488110949183865502206696330311416724942533348966038533102732536163222612755684722076382763) (53473986229955269884918383690268795975158623528497855556733643022523605322305063591979678260206917985) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (53473986229955269884918383690268795975158623528497855556733643022523605322305063591979678260206917985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (53473986229955269884918383690268795975158623528497855556733643022523605322305063591979678260206917985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (18207605960488110949183865502206696330311416724942533348966038533102732536163222612755684722076382763 : Int) * 53473986229955269884918383690268795975158623528497855556733643022523605322305063591979678260206917985 = (18207605960488110949183865502206696330311416724942533348966038533102732536163222612755684722076382763 : Int) * 53473986229955269884918383690268795975158623528497855556733643022523605322305063591979678260206917985 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G000082P04LogY ^ 2) * q11EdgeS001G000082P04LogH2)) = q11EdgeS001G000082P04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G000082P04LogY ^ 2) 1 4 q11EdgeS001G000082P04LogH2 q11EdgeS001G000082P04LogH1 q11EdgeS001G000082P04LogH2_exact hBridge32
theorem q11EdgeS001G000082P04LogH0_exact : hsum (q11EdgeS001G000082P04LogY ^ 2) 0 6 = q11EdgeS001G000082P04LogH0 := by
  have hBridge1 : q11EdgeS001G000082P04LogY = N3.frac (-346194728123) (1852828527429) := rfl
  have hInt2 : (1852828527429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1852828527429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3432973552054716605350041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-346194728123 : Int) * (-346194728123 : Int) * (3432973552054716605350041 : Int) = (119850789780157887103129 : Int) * 1852828527429 * 1852828527429 := rfl
  have hBridge6 : (q11EdgeS001G000082P04LogY * q11EdgeS001G000082P04LogY) = N3.frac (119850789780157887103129) (3432973552054716605350041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G000082P04LogY ^ 2) = (q11EdgeS001G000082P04LogY * q11EdgeS001G000082P04LogY) := pow_two q11EdgeS001G000082P04LogY
  have hBridge8 : (q11EdgeS001G000082P04LogY ^ 2) = N3.frac (119850789780157887103129) (3432973552054716605350041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G000082P04LogH0 = N3.frac (185756976404744956976704851679507564712052580398457422154364560311096386950575409559929016796023114895384844473222047762352812) (183574780450374546658984884171162183637009199576581780242875855149316645059568750339788003973446943478129120427533730703387385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G000082P04LogH1 = N3.frac (18207605960488110949183865502206696330311416724942533348966038533102732536163222612755684722076382763) (53473986229955269884918383690268795975158623528497855556733643022523605322305063591979678260206917985) := rfl
  have hInt19 : (3432973552054716605350041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (53473986229955269884918383690268795975158623528497855556733643022523605322305063591979678260206917985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (183574780450374546658984884171162183637009199576581780242875855149316645059568750339788003973446943478129120427533730703387385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (119850789780157887103129 : Int) * (18207605960488110949183865502206696330311416724942533348966038533102732536163222612755684722076382763 : Int) * (183574780450374546658984884171162183637009199576581780242875855149316645059568750339788003973446943478129120427533730703387385 : Int) = (2182195954370410317719967508345381075043380821875641911488705161779741891006659220141012822576171417255724045688317058965427 : Int) * 3432973552054716605350041 * 53473986229955269884918383690268795975158623528497855556733643022523605322305063591979678260206917985 := rfl
  have hBridge23 : ((q11EdgeS001G000082P04LogY ^ 2) * q11EdgeS001G000082P04LogH1) = N3.frac (2182195954370410317719967508345381075043380821875641911488705161779741891006659220141012822576171417255724045688317058965427) (183574780450374546658984884171162183637009199576581780242875855149316645059568750339788003973446943478129120427533730703387385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (183574780450374546658984884171162183637009199576581780242875855149316645059568750339788003973446943478129120427533730703387385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (183574780450374546658984884171162183637009199576581780242875855149316645059568750339788003973446943478129120427533730703387385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 183574780450374546658984884171162183637009199576581780242875855149316645059568750339788003973446943478129120427533730703387385 + (2182195954370410317719967508345381075043380821875641911488705161779741891006659220141012822576171417255724045688317058965427 : Int) * 1) * (183574780450374546658984884171162183637009199576581780242875855149316645059568750339788003973446943478129120427533730703387385 : Int) = (185756976404744956976704851679507564712052580398457422154364560311096386950575409559929016796023114895384844473222047762352812 : Int) * 1 * 183574780450374546658984884171162183637009199576581780242875855149316645059568750339788003973446943478129120427533730703387385 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G000082P04LogY ^ 2) * q11EdgeS001G000082P04LogH1)) = N3.frac (185756976404744956976704851679507564712052580398457422154364560311096386950575409559929016796023114895384844473222047762352812) (183574780450374546658984884171162183637009199576581780242875855149316645059568750339788003973446943478129120427533730703387385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (183574780450374546658984884171162183637009199576581780242875855149316645059568750339788003973446943478129120427533730703387385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (183574780450374546658984884171162183637009199576581780242875855149316645059568750339788003973446943478129120427533730703387385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (185756976404744956976704851679507564712052580398457422154364560311096386950575409559929016796023114895384844473222047762352812 : Int) * 183574780450374546658984884171162183637009199576581780242875855149316645059568750339788003973446943478129120427533730703387385 = (185756976404744956976704851679507564712052580398457422154364560311096386950575409559929016796023114895384844473222047762352812 : Int) * 183574780450374546658984884171162183637009199576581780242875855149316645059568750339788003973446943478129120427533730703387385 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G000082P04LogY ^ 2) * q11EdgeS001G000082P04LogH1)) = q11EdgeS001G000082P04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G000082P04LogY ^ 2) 0 5 q11EdgeS001G000082P04LogH1 q11EdgeS001G000082P04LogH0 q11EdgeS001G000082P04LogH1_exact hBridge32
theorem q11EdgeS001G000082P04LogP0_exact : (q11EdgeS001G000082P04LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G000082P04LogP0 := by
  have hBridge1 : q11EdgeS001G000082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G000082P04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G000082P04LogP1_exact : (q11EdgeS001G000082P04LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G000082P04LogP1 := by
  have hBridge1 : q11EdgeS001G000082P04LogP1 = N3.frac (119850789780157887103129) (3432973552054716605350041) := rfl
  have hBridge2 : q11EdgeS001G000082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G000082P04LogY = N3.frac (-346194728123) (1852828527429) := rfl
  have hInt4 : (1852828527429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1852828527429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3432973552054716605350041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-346194728123 : Int) * (-346194728123 : Int) * (3432973552054716605350041 : Int) = (119850789780157887103129 : Int) * 1852828527429 * 1852828527429 := rfl
  have hBridge8 : (q11EdgeS001G000082P04LogY * q11EdgeS001G000082P04LogY) = N3.frac (119850789780157887103129) (3432973552054716605350041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G000082P04LogY ^ 2) = (q11EdgeS001G000082P04LogY * q11EdgeS001G000082P04LogY) := pow_two q11EdgeS001G000082P04LogY
  have hBridge10 : (q11EdgeS001G000082P04LogY ^ 2) = N3.frac (119850789780157887103129) (3432973552054716605350041) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3432973552054716605350041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3432973552054716605350041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (119850789780157887103129 : Int) * (3432973552054716605350041 : Int) = (119850789780157887103129 : Int) * 1 * 3432973552054716605350041 := rfl
  have hBridge15 : (q11EdgeS001G000082P04LogP0 * (q11EdgeS001G000082P04LogY ^ 2)) = N3.frac (119850789780157887103129) (3432973552054716605350041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3432973552054716605350041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3432973552054716605350041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (119850789780157887103129 : Int) * 3432973552054716605350041 = (119850789780157887103129 : Int) * 3432973552054716605350041 := rfl
  have hBridge19 : (q11EdgeS001G000082P04LogP0 * (q11EdgeS001G000082P04LogY ^ 2)) = q11EdgeS001G000082P04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G000082P04LogY ^ 2) 0 q11EdgeS001G000082P04LogP0 q11EdgeS001G000082P04LogP1 q11EdgeS001G000082P04LogP0_exact hBridge19
theorem q11EdgeS001G000082P04LogP2_exact : (q11EdgeS001G000082P04LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G000082P04LogP2 := by
  have hBridge1 : q11EdgeS001G000082P04LogP2 = N3.frac (14364211810927598236412198846780574467481590641) (11785307409107178022046818817132296135384138701681) := rfl
  have hBridge2 : q11EdgeS001G000082P04LogP1 = N3.frac (119850789780157887103129) (3432973552054716605350041) := rfl
  have hBridge3 : q11EdgeS001G000082P04LogY = N3.frac (-346194728123) (1852828527429) := rfl
  have hInt4 : (1852828527429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1852828527429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3432973552054716605350041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-346194728123 : Int) * (-346194728123 : Int) * (3432973552054716605350041 : Int) = (119850789780157887103129 : Int) * 1852828527429 * 1852828527429 := rfl
  have hBridge8 : (q11EdgeS001G000082P04LogY * q11EdgeS001G000082P04LogY) = N3.frac (119850789780157887103129) (3432973552054716605350041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G000082P04LogY ^ 2) = (q11EdgeS001G000082P04LogY * q11EdgeS001G000082P04LogY) := pow_two q11EdgeS001G000082P04LogY
  have hBridge10 : (q11EdgeS001G000082P04LogY ^ 2) = N3.frac (119850789780157887103129) (3432973552054716605350041) := hBridge9.trans hBridge8
  have hInt11 : (3432973552054716605350041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3432973552054716605350041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11785307409107178022046818817132296135384138701681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (119850789780157887103129 : Int) * (119850789780157887103129 : Int) * (11785307409107178022046818817132296135384138701681 : Int) = (14364211810927598236412198846780574467481590641 : Int) * 3432973552054716605350041 * 3432973552054716605350041 := rfl
  have hBridge15 : (q11EdgeS001G000082P04LogP1 * (q11EdgeS001G000082P04LogY ^ 2)) = N3.frac (14364211810927598236412198846780574467481590641) (11785307409107178022046818817132296135384138701681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11785307409107178022046818817132296135384138701681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11785307409107178022046818817132296135384138701681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (14364211810927598236412198846780574467481590641 : Int) * 11785307409107178022046818817132296135384138701681 = (14364211810927598236412198846780574467481590641 : Int) * 11785307409107178022046818817132296135384138701681 := rfl
  have hBridge19 : (q11EdgeS001G000082P04LogP1 * (q11EdgeS001G000082P04LogY ^ 2)) = q11EdgeS001G000082P04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G000082P04LogY ^ 2) 1 q11EdgeS001G000082P04LogP1 q11EdgeS001G000082P04LogP2 q11EdgeS001G000082P04LogP1_exact hBridge19
theorem q11EdgeS001G000082P04LogP3_exact : (q11EdgeS001G000082P04LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G000082P04LogP3 := by
  have hBridge1 : q11EdgeS001G000082P04LogP3 = N3.frac (1721562130109144606824095910964961751652046865365087579138444528215689) (40458648638299438097475433558239399896544445109121137453043091408280118921) := rfl
  have hBridge2 : q11EdgeS001G000082P04LogP2 = N3.frac (14364211810927598236412198846780574467481590641) (11785307409107178022046818817132296135384138701681) := rfl
  have hBridge3 : q11EdgeS001G000082P04LogY = N3.frac (-346194728123) (1852828527429) := rfl
  have hInt4 : (1852828527429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1852828527429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3432973552054716605350041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-346194728123 : Int) * (-346194728123 : Int) * (3432973552054716605350041 : Int) = (119850789780157887103129 : Int) * 1852828527429 * 1852828527429 := rfl
  have hBridge8 : (q11EdgeS001G000082P04LogY * q11EdgeS001G000082P04LogY) = N3.frac (119850789780157887103129) (3432973552054716605350041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G000082P04LogY ^ 2) = (q11EdgeS001G000082P04LogY * q11EdgeS001G000082P04LogY) := pow_two q11EdgeS001G000082P04LogY
  have hBridge10 : (q11EdgeS001G000082P04LogY ^ 2) = N3.frac (119850789780157887103129) (3432973552054716605350041) := hBridge9.trans hBridge8
  have hInt11 : (11785307409107178022046818817132296135384138701681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3432973552054716605350041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (40458648638299438097475433558239399896544445109121137453043091408280118921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14364211810927598236412198846780574467481590641 : Int) * (119850789780157887103129 : Int) * (40458648638299438097475433558239399896544445109121137453043091408280118921 : Int) = (1721562130109144606824095910964961751652046865365087579138444528215689 : Int) * 11785307409107178022046818817132296135384138701681 * 3432973552054716605350041 := rfl
  have hBridge15 : (q11EdgeS001G000082P04LogP2 * (q11EdgeS001G000082P04LogY ^ 2)) = N3.frac (1721562130109144606824095910964961751652046865365087579138444528215689) (40458648638299438097475433558239399896544445109121137453043091408280118921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (40458648638299438097475433558239399896544445109121137453043091408280118921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (40458648638299438097475433558239399896544445109121137453043091408280118921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1721562130109144606824095910964961751652046865365087579138444528215689 : Int) * 40458648638299438097475433558239399896544445109121137453043091408280118921 = (1721562130109144606824095910964961751652046865365087579138444528215689 : Int) * 40458648638299438097475433558239399896544445109121137453043091408280118921 := rfl
  have hBridge19 : (q11EdgeS001G000082P04LogP2 * (q11EdgeS001G000082P04LogY ^ 2)) = q11EdgeS001G000082P04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G000082P04LogY ^ 2) 2 q11EdgeS001G000082P04LogP2 q11EdgeS001G000082P04LogP3 q11EdgeS001G000082P04LogP2_exact hBridge19
theorem q11EdgeS001G000082P04LogP4_exact : (q11EdgeS001G000082P04LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G000082P04LogP4 := by
  have hBridge1 : q11EdgeS001G000082P04LogP4 = N3.frac (206330580949191911185674995894182838031246748685567701608166667428213369377053456239498790881) (138893470727156545155632165429269599935476944229864559887619852006554819018974191147999164312225761) := rfl
  have hBridge2 : q11EdgeS001G000082P04LogP3 = N3.frac (1721562130109144606824095910964961751652046865365087579138444528215689) (40458648638299438097475433558239399896544445109121137453043091408280118921) := rfl
  have hBridge3 : q11EdgeS001G000082P04LogY = N3.frac (-346194728123) (1852828527429) := rfl
  have hInt4 : (1852828527429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1852828527429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3432973552054716605350041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-346194728123 : Int) * (-346194728123 : Int) * (3432973552054716605350041 : Int) = (119850789780157887103129 : Int) * 1852828527429 * 1852828527429 := rfl
  have hBridge8 : (q11EdgeS001G000082P04LogY * q11EdgeS001G000082P04LogY) = N3.frac (119850789780157887103129) (3432973552054716605350041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G000082P04LogY ^ 2) = (q11EdgeS001G000082P04LogY * q11EdgeS001G000082P04LogY) := pow_two q11EdgeS001G000082P04LogY
  have hBridge10 : (q11EdgeS001G000082P04LogY ^ 2) = N3.frac (119850789780157887103129) (3432973552054716605350041) := hBridge9.trans hBridge8
  have hInt11 : (40458648638299438097475433558239399896544445109121137453043091408280118921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3432973552054716605350041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (138893470727156545155632165429269599935476944229864559887619852006554819018974191147999164312225761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1721562130109144606824095910964961751652046865365087579138444528215689 : Int) * (119850789780157887103129 : Int) * (138893470727156545155632165429269599935476944229864559887619852006554819018974191147999164312225761 : Int) = (206330580949191911185674995894182838031246748685567701608166667428213369377053456239498790881 : Int) * 40458648638299438097475433558239399896544445109121137453043091408280118921 * 3432973552054716605350041 := rfl
  have hBridge15 : (q11EdgeS001G000082P04LogP3 * (q11EdgeS001G000082P04LogY ^ 2)) = N3.frac (206330580949191911185674995894182838031246748685567701608166667428213369377053456239498790881) (138893470727156545155632165429269599935476944229864559887619852006554819018974191147999164312225761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (138893470727156545155632165429269599935476944229864559887619852006554819018974191147999164312225761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (138893470727156545155632165429269599935476944229864559887619852006554819018974191147999164312225761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (206330580949191911185674995894182838031246748685567701608166667428213369377053456239498790881 : Int) * 138893470727156545155632165429269599935476944229864559887619852006554819018974191147999164312225761 = (206330580949191911185674995894182838031246748685567701608166667428213369377053456239498790881 : Int) * 138893470727156545155632165429269599935476944229864559887619852006554819018974191147999164312225761 := rfl
  have hBridge19 : (q11EdgeS001G000082P04LogP3 * (q11EdgeS001G000082P04LogY ^ 2)) = q11EdgeS001G000082P04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G000082P04LogY ^ 2) 3 q11EdgeS001G000082P04LogP3 q11EdgeS001G000082P04LogP4 q11EdgeS001G000082P04LogP3_exact hBridge19
theorem q11EdgeS001G000082P04LogP5_exact : (q11EdgeS001G000082P04LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G000082P04LogP5 := by
  have hBridge1 : q11EdgeS001G000082P04LogP5 = N3.frac (24728883082559449546103756026306655722510964645341887284132315362039693883963581909037650327974343630299099251766649) (476817611559414406906454244600421256200023895004108520111365857530692584570308442441007802528433619423712001110477222606201) := rfl
  have hBridge2 : q11EdgeS001G000082P04LogP4 = N3.frac (206330580949191911185674995894182838031246748685567701608166667428213369377053456239498790881) (138893470727156545155632165429269599935476944229864559887619852006554819018974191147999164312225761) := rfl
  have hBridge3 : q11EdgeS001G000082P04LogY = N3.frac (-346194728123) (1852828527429) := rfl
  have hInt4 : (1852828527429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1852828527429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3432973552054716605350041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-346194728123 : Int) * (-346194728123 : Int) * (3432973552054716605350041 : Int) = (119850789780157887103129 : Int) * 1852828527429 * 1852828527429 := rfl
  have hBridge8 : (q11EdgeS001G000082P04LogY * q11EdgeS001G000082P04LogY) = N3.frac (119850789780157887103129) (3432973552054716605350041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G000082P04LogY ^ 2) = (q11EdgeS001G000082P04LogY * q11EdgeS001G000082P04LogY) := pow_two q11EdgeS001G000082P04LogY
  have hBridge10 : (q11EdgeS001G000082P04LogY ^ 2) = N3.frac (119850789780157887103129) (3432973552054716605350041) := hBridge9.trans hBridge8
  have hInt11 : (138893470727156545155632165429269599935476944229864559887619852006554819018974191147999164312225761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3432973552054716605350041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (476817611559414406906454244600421256200023895004108520111365857530692584570308442441007802528433619423712001110477222606201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (206330580949191911185674995894182838031246748685567701608166667428213369377053456239498790881 : Int) * (119850789780157887103129 : Int) * (476817611559414406906454244600421256200023895004108520111365857530692584570308442441007802528433619423712001110477222606201 : Int) = (24728883082559449546103756026306655722510964645341887284132315362039693883963581909037650327974343630299099251766649 : Int) * 138893470727156545155632165429269599935476944229864559887619852006554819018974191147999164312225761 * 3432973552054716605350041 := rfl
  have hBridge15 : (q11EdgeS001G000082P04LogP4 * (q11EdgeS001G000082P04LogY ^ 2)) = N3.frac (24728883082559449546103756026306655722510964645341887284132315362039693883963581909037650327974343630299099251766649) (476817611559414406906454244600421256200023895004108520111365857530692584570308442441007802528433619423712001110477222606201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (476817611559414406906454244600421256200023895004108520111365857530692584570308442441007802528433619423712001110477222606201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (476817611559414406906454244600421256200023895004108520111365857530692584570308442441007802528433619423712001110477222606201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (24728883082559449546103756026306655722510964645341887284132315362039693883963581909037650327974343630299099251766649 : Int) * 476817611559414406906454244600421256200023895004108520111365857530692584570308442441007802528433619423712001110477222606201 = (24728883082559449546103756026306655722510964645341887284132315362039693883963581909037650327974343630299099251766649 : Int) * 476817611559414406906454244600421256200023895004108520111365857530692584570308442441007802528433619423712001110477222606201 := rfl
  have hBridge19 : (q11EdgeS001G000082P04LogP4 * (q11EdgeS001G000082P04LogY ^ 2)) = q11EdgeS001G000082P04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G000082P04LogY ^ 2) 4 q11EdgeS001G000082P04LogP4 q11EdgeS001G000082P04LogP5 q11EdgeS001G000082P04LogP4_exact hBridge19
theorem q11EdgeS001G000082P04LogP6_exact : (q11EdgeS001G000082P04LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G000082P04LogP6 := by
  have hBridge1 : q11EdgeS001G000082P04LogP6 = N3.frac (2963776167825935343616118728809046300781355371642921975800789625627577236303318880675931460179353577862936108813263061046726707646105744721) (1636902249637368976593269185513263687853614836260406046275192927001868983197687965044557931074536540702595897304845945080721660327505128145902204241) := rfl
  have hBridge2 : q11EdgeS001G000082P04LogP5 = N3.frac (24728883082559449546103756026306655722510964645341887284132315362039693883963581909037650327974343630299099251766649) (476817611559414406906454244600421256200023895004108520111365857530692584570308442441007802528433619423712001110477222606201) := rfl
  have hBridge3 : q11EdgeS001G000082P04LogY = N3.frac (-346194728123) (1852828527429) := rfl
  have hInt4 : (1852828527429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1852828527429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3432973552054716605350041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-346194728123 : Int) * (-346194728123 : Int) * (3432973552054716605350041 : Int) = (119850789780157887103129 : Int) * 1852828527429 * 1852828527429 := rfl
  have hBridge8 : (q11EdgeS001G000082P04LogY * q11EdgeS001G000082P04LogY) = N3.frac (119850789780157887103129) (3432973552054716605350041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G000082P04LogY ^ 2) = (q11EdgeS001G000082P04LogY * q11EdgeS001G000082P04LogY) := pow_two q11EdgeS001G000082P04LogY
  have hBridge10 : (q11EdgeS001G000082P04LogY ^ 2) = N3.frac (119850789780157887103129) (3432973552054716605350041) := hBridge9.trans hBridge8
  have hInt11 : (476817611559414406906454244600421256200023895004108520111365857530692584570308442441007802528433619423712001110477222606201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3432973552054716605350041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1636902249637368976593269185513263687853614836260406046275192927001868983197687965044557931074536540702595897304845945080721660327505128145902204241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (24728883082559449546103756026306655722510964645341887284132315362039693883963581909037650327974343630299099251766649 : Int) * (119850789780157887103129 : Int) * (1636902249637368976593269185513263687853614836260406046275192927001868983197687965044557931074536540702595897304845945080721660327505128145902204241 : Int) = (2963776167825935343616118728809046300781355371642921975800789625627577236303318880675931460179353577862936108813263061046726707646105744721 : Int) * 476817611559414406906454244600421256200023895004108520111365857530692584570308442441007802528433619423712001110477222606201 * 3432973552054716605350041 := rfl
  have hBridge15 : (q11EdgeS001G000082P04LogP5 * (q11EdgeS001G000082P04LogY ^ 2)) = N3.frac (2963776167825935343616118728809046300781355371642921975800789625627577236303318880675931460179353577862936108813263061046726707646105744721) (1636902249637368976593269185513263687853614836260406046275192927001868983197687965044557931074536540702595897304845945080721660327505128145902204241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1636902249637368976593269185513263687853614836260406046275192927001868983197687965044557931074536540702595897304845945080721660327505128145902204241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1636902249637368976593269185513263687853614836260406046275192927001868983197687965044557931074536540702595897304845945080721660327505128145902204241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2963776167825935343616118728809046300781355371642921975800789625627577236303318880675931460179353577862936108813263061046726707646105744721 : Int) * 1636902249637368976593269185513263687853614836260406046275192927001868983197687965044557931074536540702595897304845945080721660327505128145902204241 = (2963776167825935343616118728809046300781355371642921975800789625627577236303318880675931460179353577862936108813263061046726707646105744721 : Int) * 1636902249637368976593269185513263687853614836260406046275192927001868983197687965044557931074536540702595897304845945080721660327505128145902204241 := rfl
  have hBridge19 : (q11EdgeS001G000082P04LogP5 * (q11EdgeS001G000082P04LogY ^ 2)) = q11EdgeS001G000082P04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G000082P04LogY ^ 2) 5 q11EdgeS001G000082P04LogP5 q11EdgeS001G000082P04LogP6 q11EdgeS001G000082P04LogP5_exact hBridge19
def q11EdgeS001G000082P04LogPositive : QI := ⟨((554241251651 : Rat) / 549755813888), ((554241252423 : Rat) / 549755813888)⟩
theorem q11EdgeS001G000082P04LogPositive_exact : logPos q11EdgeS001G000082P04LogArgument q11EdgeS001G000082P04LogK = q11EdgeS001G000082P04LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G000082P04LogArgument q11EdgeS001G000082P04LogK q11EdgeS001G000082P04LogDown q11EdgeS001G000082P04LogUp q11EdgeS001G000082P04LogY q11EdgeS001G000082P04LogH0 q11EdgeS001G000082P04LogP6 q11EdgeS001G000082P04LogPositive
    q11EdgeS001G000082P04LogDown_exact q11EdgeS001G000082P04LogUp_exact q11EdgeS001G000082P04LogY_exact q11EdgeS001G000082P04LogH0_exact q11EdgeS001G000082P04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G000082P04LogDown = N3.frac (753316899653) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G000082P04LogUp = N3.frac (376658449827) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G000082P04LogY = N3.frac (-346194728123) (1852828527429) := rfl
  have hBridge7 : q11EdgeS001G000082P04LogH0 = N3.frac (185756976404744956976704851679507564712052580398457422154364560311096386950575409559929016796023114895384844473222047762352812) (183574780450374546658984884171162183637009199576581780242875855149316645059568750339788003973446943478129120427533730703387385) := rfl
  have hBridge8 : q11EdgeS001G000082P04LogP6 = N3.frac (2963776167825935343616118728809046300781355371642921975800789625627577236303318880675931460179353577862936108813263061046726707646105744721) (1636902249637368976593269185513263687853614836260406046275192927001868983197687965044557931074536540702595897304845945080721660327505128145902204241) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (753316899653 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 753316899652 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G000082P04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1852828527429 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1852828527428 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-346194728123 : Int) * 1 < (0 : Int) * 1852828527429 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 346194728122 rfl
  have hBridge16 : q11EdgeS001G000082P04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G000082P04LogY) = N3.frac (346194728123) (1852828527429) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-346194728123) (1852828527429))
  have hInt18 : (1852828527429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (183574780450374546658984884171162183637009199576581780242875855149316645059568750339788003973446943478129120427533730703387385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (340132590134969448697670414770824559895691834717203990200798956664367466381359435677855150790160901101842973669670325165383892931685083165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-346194728123 : Int) * (185756976404744956976704851679507564712052580398457422154364560311096386950575409559929016796023114895384844473222047762352812 : Int) * (340132590134969448697670414770824559895691834717203990200798956664367466381359435677855150790160901101842973669670325165383892931685083165 : Int) = (-64308085943391206387705668171602161296010871852324566271321675894726449980402058951009001044877922808831347819861745978897052265144531876 : Int) * 1852828527429 * 183574780450374546658984884171162183637009199576581780242875855149316645059568750339788003973446943478129120427533730703387385 := rfl
  have hBridge22 : (q11EdgeS001G000082P04LogY * q11EdgeS001G000082P04LogH0) = N3.frac (-64308085943391206387705668171602161296010871852324566271321675894726449980402058951009001044877922808831347819861745978897052265144531876) (340132590134969448697670414770824559895691834717203990200798956664367466381359435677855150790160901101842973669670325165383892931685083165) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (340132590134969448697670414770824559895691834717203990200798956664367466381359435677855150790160901101842973669670325165383892931685083165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (340132590134969448697670414770824559895691834717203990200798956664367466381359435677855150790160901101842973669670325165383892931685083165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-64308085943391206387705668171602161296010871852324566271321675894726449980402058951009001044877922808831347819861745978897052265144531876 : Int) * (340132590134969448697670414770824559895691834717203990200798956664367466381359435677855150790160901101842973669670325165383892931685083165 : Int) = (-128616171886782412775411336343204322592021743704649132542643351789452899960804117902018002089755845617662695639723491957794104530289063752 : Int) * 1 * 340132590134969448697670414770824559895691834717203990200798956664367466381359435677855150790160901101842973669670325165383892931685083165 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G000082P04LogY * q11EdgeS001G000082P04LogH0)) = N3.frac (-128616171886782412775411336343204322592021743704649132542643351789452899960804117902018002089755845617662695639723491957794104530289063752) (340132590134969448697670414770824559895691834717203990200798956664367466381359435677855150790160901101842973669670325165383892931685083165) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1852828527429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1636902249637368976593269185513263687853614836260406046275192927001868983197687965044557931074536540702595897304845945080721660327505128145902204241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3032899184740823710151235714067542578313591090782915087897673741429749200068961735870943897803116418348642477440994622329615320441235256448017922144497228626389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (346194728123 : Int) * (2963776167825935343616118728809046300781355371642921975800789625627577236303318880675931460179353577862936108813263061046726707646105744721 : Int) * (3032899184740823710151235714067542578313591090782915087897673741429749200068961735870943897803116418348642477440994622329615320441235256448017922144497228626389 : Int) = (1026043684637926506271358807000536151681920205353366997249656349652858054573211205458176770326573712706146477549127149595550304352626483593395037488683 : Int) * 1852828527429 * 1636902249637368976593269185513263687853614836260406046275192927001868983197687965044557931074536540702595897304845945080721660327505128145902204241 := rfl
  have hBridge32 : ((-q11EdgeS001G000082P04LogY) * q11EdgeS001G000082P04LogP6) = N3.frac (1026043684637926506271358807000536151681920205353366997249656349652858054573211205458176770326573712706146477549127149595550304352626483593395037488683) (3032899184740823710151235714067542578313591090782915087897673741429749200068961735870943897803116418348642477440994622329615320441235256448017922144497228626389) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1852828527429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1852828527429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3432973552054716605350041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-346194728123 : Int) * (-346194728123 : Int) * (3432973552054716605350041 : Int) = (119850789780157887103129 : Int) * 1852828527429 * 1852828527429 := rfl
  have hBridge37 : (q11EdgeS001G000082P04LogY * q11EdgeS001G000082P04LogY) = N3.frac (119850789780157887103129) (3432973552054716605350041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G000082P04LogY ^ 2) = (q11EdgeS001G000082P04LogY * q11EdgeS001G000082P04LogY) := pow_two q11EdgeS001G000082P04LogY
  have hBridge39 : (q11EdgeS001G000082P04LogY ^ 2) = N3.frac (119850789780157887103129) (3432973552054716605350041) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3432973552054716605350041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3432973552054716605350041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3432973552054716605350041 - (119850789780157887103129 : Int) * 1) * (3432973552054716605350041 : Int) = (3313122762274558718246912 : Int) * 1 * 3432973552054716605350041 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G000082P04LogY ^ 2)) = N3.frac (3313122762274558718246912) (3432973552054716605350041) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (3032899184740823710151235714067542578313591090782915087897673741429749200068961735870943897803116418348642477440994622329615320441235256448017922144497228626389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3432973552054716605350041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (2927015653422260521133253466104427527485439001971115767603845341034487384276149814769514922176347946118651094095840067642299954324450231164240227311828596686848 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3313122762274558718246912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1026043684637926506271358807000536151681920205353366997249656349652858054573211205458176770326573712706146477549127149595550304352626483593395037488683 : Int) * 3432973552054716605350041 * (2927015653422260521133253466104427527485439001971115767603845341034487384276149814769514922176347946118651094095840067642299954324450231164240227311828596686848 : Int) = (1026043684637926506271358807000536151681920205353366997249656349652858054573211205458176770326573712706146477549127149595550304352626483593395037488683 : Int) * 3032899184740823710151235714067542578313591090782915087897673741429749200068961735870943897803116418348642477440994622329615320441235256448017922144497228626389 * (3313122762274558718246912 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G000082P04LogY) * q11EdgeS001G000082P04LogP6) / ((1 : Rat) - (q11EdgeS001G000082P04LogY ^ 2))) = N3.frac (1026043684637926506271358807000536151681920205353366997249656349652858054573211205458176770326573712706146477549127149595550304352626483593395037488683) (2927015653422260521133253466104427527485439001971115767603845341034487384276149814769514922176347946118651094095840067642299954324450231164240227311828596686848) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2927015653422260521133253466104427527485439001971115767603845341034487384276149814769514922176347946118651094095840067642299954324450231164240227311828596686848 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1463507826711130260566626733052213763742719500985557883801922670517243692138074907384757461088173973059325547047920033821149977162225115582120113655914298343424 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (1026043684637926506271358807000536151681920205353366997249656349652858054573211205458176770326573712706146477549127149595550304352626483593395037488683 : Int) * (1463507826711130260566626733052213763742719500985557883801922670517243692138074907384757461088173973059325547047920033821149977162225115582120113655914298343424 : Int) = (1026043684637926506271358807000536151681920205353366997249656349652858054573211205458176770326573712706146477549127149595550304352626483593395037488683 : Int) * 1 * 2927015653422260521133253466104427527485439001971115767603845341034487384276149814769514922176347946118651094095840067642299954324450231164240227311828596686848 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G000082P04LogY) * q11EdgeS001G000082P04LogP6) / ((1 : Rat) - (q11EdgeS001G000082P04LogY ^ 2)))) = N3.frac (1026043684637926506271358807000536151681920205353366997249656349652858054573211205458176770326573712706146477549127149595550304352626483593395037488683) (1463507826711130260566626733052213763742719500985557883801922670517243692138074907384757461088173973059325547047920033821149977162225115582120113655914298343424) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS001G000082P04LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS001G000082P04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS001G000082P04LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G000082P04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((376658449827 : Int) * 1099511627776 - (753316899653 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS001G000082P04LogUp - q11EdgeS001G000082P04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (753316899653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (753316899653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (753316899653 : Int) = (1 : Int) * 1099511627776 * (753316899653 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G000082P04LogUp - q11EdgeS001G000082P04LogDown) / q11EdgeS001G000082P04LogDown) = N3.frac (1) (753316899653) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (340132590134969448697670414770824559895691834717203990200798956664367466381359435677855150790160901101842973669670325165383892931685083165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1463507826711130260566626733052213763742719500985557883801922670517243692138074907384757461088173973059325547047920033821149977162225115582120113655914298343424 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (563450513283785150318151292225102299040947007879439785263740228149138821473158839343131622518946979627840335613449213021142741207456669499116243757527004862218240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-128616171886782412775411336343204322592021743704649132542643351789452899960804117902018002089755845617662695639723491957794104530289063752 : Int) * 1463507826711130260566626733052213763742719500985557883801922670517243692138074907384757461088173973059325547047920033821149977162225115582120113655914298343424 - (1026043684637926506271358807000536151681920205353366997249656349652858054573211205458176770326573712706146477549127149595550304352626483593395037488683 : Int) * 340132590134969448697670414770824559895691834717203990200798956664367466381359435677855150790160901101842973669670325165383892931685083165) * (563450513283785150318151292225102299040947007879439785263740228149138821473158839343131622518946979627840335613449213021142741207456669499116243757527004862218240 : Int) = (-213060583732384813588878899404963672059545133081989498526096760798083894616327041138769089977775375458002869891878011764367249774746208101009865420933151055709867 : Int) * 340132590134969448697670414770824559895691834717203990200798956664367466381359435677855150790160901101842973669670325165383892931685083165 * 1463507826711130260566626733052213763742719500985557883801922670517243692138074907384757461088173973059325547047920033821149977162225115582120113655914298343424 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G000082P04LogY * q11EdgeS001G000082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G000082P04LogY) * q11EdgeS001G000082P04LogP6) / ((1 : Rat) - (q11EdgeS001G000082P04LogY ^ 2))))) = N3.frac (-213060583732384813588878899404963672059545133081989498526096760798083894616327041138769089977775375458002869891878011764367249774746208101009865420933151055709867) (563450513283785150318151292225102299040947007879439785263740228149138821473158839343131622518946979627840335613449213021142741207456669499116243757527004862218240) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G000082P04LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (563450513283785150318151292225102299040947007879439785263740228149138821473158839343131622518946979627840335613449213021142741207456669499116243757527004862218240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (53734828308466448814215783331403951553435040271705606962560675444520837924304851469338571788687417948516877709717675497164034004922549199973701835396481024000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-213060583732384813588878899404963672059545133081989498526096760798083894616327041138769089977775375458002869891878011764367249774746208101009865420933151055709867 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 563450513283785150318151292225102299040947007879439785263740228149138821473158839343131622518946979627840335613449213021142741207456669499116243757527004862218240) * (53734828308466448814215783331403951553435040271705606962560675444520837924304851469338571788687417948516877709717675497164034004922549199973701835396481024000000000000000000000 : Int) = (54173248825362640738738969047651449027706117582519121656813042180483876271469056172419517819466273722588072705746753393018091325718726915995099092971577298182903587507487459141 : Int) * 563450513283785150318151292225102299040947007879439785263740228149138821473158839343131622518946979627840335613449213021142741207456669499116243757527004862218240 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G000082P04LogY * q11EdgeS001G000082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G000082P04LogY) * q11EdgeS001G000082P04LogP6) / ((1 : Rat) - (q11EdgeS001G000082P04LogY ^ 2))))) + ((q11EdgeS001G000082P04LogK : Rat) * L2.lo)) = N3.frac (54173248825362640738738969047651449027706117582519121656813042180483876271469056172419517819466273722588072705746753393018091325718726915995099092971577298182903587507487459141) (53734828308466448814215783331403951553435040271705606962560675444520837924304851469338571788687417948516877709717675497164034004922549199973701835396481024000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (340132590134969448697670414770824559895691834717203990200798956664367466381359435677855150790160901101842973669670325165383892931685083165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1463507826711130260566626733052213763742719500985557883801922670517243692138074907384757461088173973059325547047920033821149977162225115582120113655914298343424 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (187816837761261716772717097408367433013649002626479928421246742716379607157719613114377207506315659875946778537816404340380913735818889833038747919175668287406080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-128616171886782412775411336343204322592021743704649132542643351789452899960804117902018002089755845617662695639723491957794104530289063752 : Int) * 1463507826711130260566626733052213763742719500985557883801922670517243692138074907384757461088173973059325547047920033821149977162225115582120113655914298343424 + (1026043684637926506271358807000536151681920205353366997249656349652858054573211205458176770326573712706146477549127149595550304352626483593395037488683 : Int) * 340132590134969448697670414770824559895691834717203990200798956664367466381359435677855150790160901101842973669670325165383892931685083165) * (187816837761261716772717097408367433013649002626479928421246742716379607157719613114377207506315659875946778537816404340380913735818889833038747919175668287406080 : Int) = (-71020194314110392139225163192005796889710765428970313468001390971949501794542113039132153924993087435513703702715074683846448195390824583162491018006324063141319 : Int) * 340132590134969448697670414770824559895691834717203990200798956664367466381359435677855150790160901101842973669670325165383892931685083165 * 1463507826711130260566626733052213763742719500985557883801922670517243692138074907384757461088173973059325547047920033821149977162225115582120113655914298343424 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G000082P04LogY * q11EdgeS001G000082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G000082P04LogY) * q11EdgeS001G000082P04LogP6) / ((1 : Rat) - (q11EdgeS001G000082P04LogY ^ 2))))) = N3.frac (-71020194314110392139225163192005796889710765428970313468001390971949501794542113039132153924993087435513703702715074683846448195390824583162491018006324063141319) (187816837761261716772717097408367433013649002626479928421246742716379607157719613114377207506315659875946778537816404340380913735818889833038747919175668287406080) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (187816837761261716772717097408367433013649002626479928421246742716379607157719613114377207506315659875946778537816404340380913735818889833038747919175668287406080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (753316899653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (187816837761261716772717097408367433013649002626479928421246742716379607157719613114377207506315659875946778537816404340380913735818889833038747919175668287406080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-71020194314110392139225163192005796889710765428970313468001390971949501794542113039132153924993087435513703702715074683846448195390824583162491018006324063141319 : Int) * 753316899653 + (1 : Int) * 187816837761261716772717097408367433013649002626479928421246742716379607157719613114377207506315659875946778537816404340380913735818889833038747919175668287406080) * (187816837761261716772717097408367433013649002626479928421246742716379607157719613114377207506315659875946778537816404340380913735818889833038747919175668287406080 : Int) = (-71020194313861072313999184993287393609014881171740559509361667700018086585250272268293230278655823910979279872731449137224389843828241609478991840301412673813959 : Int) * 187816837761261716772717097408367433013649002626479928421246742716379607157719613114377207506315659875946778537816404340380913735818889833038747919175668287406080 * 753316899653 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G000082P04LogY * q11EdgeS001G000082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G000082P04LogY) * q11EdgeS001G000082P04LogP6) / ((1 : Rat) - (q11EdgeS001G000082P04LogY ^ 2))))) + ((q11EdgeS001G000082P04LogUp - q11EdgeS001G000082P04LogDown) / q11EdgeS001G000082P04LogDown)) = N3.frac (-71020194313861072313999184993287393609014881171740559509361667700018086585250272268293230278655823910979279872731449137224389843828241609478991840301412673813959) (187816837761261716772717097408367433013649002626479928421246742716379607157719613114377207506315659875946778537816404340380913735818889833038747919175668287406080) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G000082P04LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (187816837761261716772717097408367433013649002626479928421246742716379607157719613114377207506315659875946778537816404340380913735818889833038747919175668287406080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (17911609436155482938071927777134650517811680090568535654186891814840279308101617156446190596229139316172292569905891832388011334974183066657900611798827008000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-71020194313861072313999184993287393609014881171740559509361667700018086585250272268293230278655823910979279872731449137224389843828241609478991840301412673813959 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 187816837761261716772717097408367433013649002626479928421246742716379607157719613114377207506315659875946778537816404340380913735818889833038747919175668287406080) * (17911609436155482938071927777134650517811680090568535654186891814840279308101617156446190596229139316172292569905891832388011334974183066657900611798827008000000000000000000000 : Int) = (18057749633593119316121666511941614776925929122075835218437117795569709933071870016755973814500201408167406806110783741325478306263503381261188050828344750196475525196633838313 : Int) * 187816837761261716772717097408367433013649002626479928421246742716379607157719613114377207506315659875946778537816404340380913735818889833038747919175668287406080 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G000082P04LogY * q11EdgeS001G000082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G000082P04LogY) * q11EdgeS001G000082P04LogP6) / ((1 : Rat) - (q11EdgeS001G000082P04LogY ^ 2))))) + ((q11EdgeS001G000082P04LogUp - q11EdgeS001G000082P04LogDown) / q11EdgeS001G000082P04LogDown)) + ((q11EdgeS001G000082P04LogK : Rat) * L2.hi)) = N3.frac (18057749633593119316121666511941614776925929122075835218437117795569709933071870016755973814500201408167406806110783741325478306263503381261188050828344750196475525196633838313) (17911609436155482938071927777134650517811680090568535654186891814840279308101617156446190596229139316172292569905891832388011334974183066657900611798827008000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (53734828308466448814215783331403951553435040271705606962560675444520837924304851469338571788687417948516877709717675497164034004922549199973701835396481024000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1108482503302 : Int) * 53734828308466448814215783331403951553435040271705606962560675444520837924304851469338571788687417948516877709717675497164034004922549199973701835396481024000000000000000000000 ≤ (54173248825362640738738969047651449027706117582519121656813042180483876271469056172419517819466273722588072705746753393018091325718726915995099092971577298182903587507487459141 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16693649888613967953827942211840809085440008479703939563955136329064274035651199524735907893272918353396066011676851460423316718089411483556878862032109226427594788027200700416 rfl
  have hInt115 : (54173248825362640738738969047651449027706117582519121656813042180483876271469056172419517819466273722588072705746753393018091325718726915995099092971577298182903587507487459141 : Int) * 1099511627776 < ((1108482503302 : Int)+1) * 53734828308466448814215783331403951553435040271705606962560675444520837924304851469338571788687417948516877709717675497164034004922549199973701835396481024000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 37041178419852480860387841119563142467995031792001667398605539115456563888653651944602663895414499595120811698040824036740717286833137716416822973364371797572405211972799299583 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G000082P04LogY * q11EdgeS001G000082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G000082P04LogY) * q11EdgeS001G000082P04LogP6) / ((1 : Rat) - (q11EdgeS001G000082P04LogY ^ 2))))) + ((q11EdgeS001G000082P04LogK : Rat) * L2.lo))) = N3.frac (1108482503302) 1099511627776 := root129_rdn_cert (1108482503302 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (17911609436155482938071927777134650517811680090568535654186891814840279308101617156446190596229139316172292569905891832388011334974183066657900611798827008000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1108482504846 : Int)-1) * 17911609436155482938071927777134650517811680090568535654186891814840279308101617156446190596229139316172292569905891832388011334974183066657900611798827008000000000000000000000 < (18057749633593119316121666511941614776925929122075835218437117795569709933071870016755973814500201408167406806110783741325478306263503381261188050828344750196475525196633838313 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8470356867690948630602682824196019603577335041767363425527818748103730746949573186787961404859553020183810922802269801125259974435536702092238387554046767095374039369423781887 rfl
  have hInt119 : (18057749633593119316121666511941614776925929122075835218437117795569709933071870016755973814500201408167406806110783741325478306263503381261188050828344750196475525196633838313 : Int) * 1099511627776 ≤ (1108482504846 : Int) * 17911609436155482938071927777134650517811680090568535654186891814840279308101617156446190596229139316172292569905891832388011334974183066657900611798827008000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9441252568464534307469244952938630914234345048801172228659073066736548561152043969658229191369586295988481647103622031262751360538646364565662224244780240904625960630576218112 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G000082P04LogY * q11EdgeS001G000082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G000082P04LogY) * q11EdgeS001G000082P04LogP6) / ((1 : Rat) - (q11EdgeS001G000082P04LogY ^ 2))))) + ((q11EdgeS001G000082P04LogUp - q11EdgeS001G000082P04LogDown) / q11EdgeS001G000082P04LogDown)) + ((q11EdgeS001G000082P04LogK : Rat) * L2.hi))) = N3.frac (1108482504846) 1099511627776 := root129_rup_cert (1108482504846 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G000082P04LogPositive.lo = N3.frac (554241251651) (549755813888) := rfl
  have hBridge122 : q11EdgeS001G000082P04LogPositive.hi = N3.frac (554241252423) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1108482503302 : Int) * 549755813888 = (554241251651 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G000082P04LogY * q11EdgeS001G000082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G000082P04LogY) * q11EdgeS001G000082P04LogP6) / ((1 : Rat) - (q11EdgeS001G000082P04LogY ^ 2))))) + ((q11EdgeS001G000082P04LogK : Rat) * L2.lo))) = q11EdgeS001G000082P04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1108482504846 : Int) * 549755813888 = (554241252423 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G000082P04LogY * q11EdgeS001G000082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G000082P04LogY) * q11EdgeS001G000082P04LogP6) / ((1 : Rat) - (q11EdgeS001G000082P04LogY ^ 2))))) + ((q11EdgeS001G000082P04LogUp - q11EdgeS001G000082P04LogDown) / q11EdgeS001G000082P04LogDown)) + ((q11EdgeS001G000082P04LogK : Rat) * L2.hi))) = q11EdgeS001G000082P04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G000082P04LogValue : QI := ⟨((554241251651 : Rat) / 549755813888), ((554241252423 : Rat) / 549755813888)⟩
theorem q11EdgeS001G000082P04LogValue_exact : logI q11EdgeS001G000082P04LogArgument = q11EdgeS001G000082P04LogValue := by
  refine q11LogI082_exact q11EdgeS001G000082P04LogArgument q11EdgeS001G000082P04LogK q11EdgeS001G000082P04LogPositive q11EdgeS001G000082P04LogValue q11EdgeS001G000082P04LogK_exact q11EdgeS001G000082P04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G000082P04LogArgument = N3.frac (4290383878939601723566641964377262492011481) (1565518762650691635176125496485812025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1565518762650691635176125496485812025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1565518762650691635176125496485812024999999 rfl
  have hInt7 : (0 : Int) * 1565518762650691635176125496485812025000000 < (4290383878939601723566641964377262492011481 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4290383878939601723566641964377262492011480 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G000082P04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G000082P04LogPositive.lo = N3.frac (554241251651) (549755813888) := rfl
  have hBridge10 : q11EdgeS001G000082P04LogPositive.hi = N3.frac (554241252423) (549755813888) := rfl
  have hBridge11 : q11EdgeS001G000082P04LogValue.lo = N3.frac (554241251651) (549755813888) := rfl
  have hBridge12 : q11EdgeS001G000082P04LogValue.hi = N3.frac (554241252423) (549755813888) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (554241251651 : Int) * 549755813888 = (554241251651 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS001G000082P04LogPositive.lo = q11EdgeS001G000082P04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (554241252423 : Int) * 549755813888 = (554241252423 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS001G000082P04LogPositive.hi = q11EdgeS001G000082P04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G000082P04AtanMagnitude : Rat := ((2069413528459472737691 : Rat) / 88946765925000000000)
def q11EdgeS001G000082P04AtanReduced : Rat := ((88946765925000000000 : Rat) / 2069413528459472737691)
def q11EdgeS001G000082P04AtanRatio : Rat := ((88946765925000000000 : Rat) / 2069413528459472737691)
def q11EdgeS001G000082P04AtanDown : Rat := ((5907350201 : Rat) / 137438953472)
def q11EdgeS001G000082P04AtanUp : Rat := ((47258801609 : Rat) / 1099511627776)
def q11EdgeS001G000082P04AtanIndex : Nat := 0
theorem q11EdgeS001G000082P04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G000082P04AtanArgument = q11EdgeS001G000082P04AtanMagnitude := by
  have hBridge1 : q11EdgeS001G000082P04AtanArgument = N3.frac (2069413528459472737691) (88946765925000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (88946765925000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 88946765924999999999 rfl
  have hInt5 : (0 : Int) * 88946765925000000000 ≤ (2069413528459472737691 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2069413528459472737691 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G000082P04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G000082P04AtanMagnitude = N3.frac (2069413528459472737691) (88946765925000000000) := rfl
  have hInt8 : (88946765925000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (88946765925000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2069413528459472737691 : Int) * 88946765925000000000 = (2069413528459472737691 : Int) * 88946765925000000000 := rfl
  have hBridge11 : q11EdgeS001G000082P04AtanArgument = q11EdgeS001G000082P04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G000082P04AtanReduced_exact : q11AtanPArg082 q11EdgeS001G000082P04AtanMagnitude = q11EdgeS001G000082P04AtanReduced := by
  have hBridge1 : q11EdgeS001G000082P04AtanMagnitude = N3.frac (2069413528459472737691) (88946765925000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (88946765925000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 88946765924999999999 rfl
  have hInt5 : (1 : Int) * 88946765925000000000 < (2069413528459472737691 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1980466762534472737690 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G000082P04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (88946765925000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2069413528459472737691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2069413528459472737691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 88946765925000000000 * (2069413528459472737691 : Int) = (88946765925000000000 : Int) * 1 * (2069413528459472737691 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G000082P04AtanMagnitude) = N3.frac (88946765925000000000) (2069413528459472737691) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G000082P04AtanReduced = N3.frac (88946765925000000000) (2069413528459472737691) := rfl
  have hInt14 : (2069413528459472737691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2069413528459472737691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (88946765925000000000 : Int) * 2069413528459472737691 = (88946765925000000000 : Int) * 2069413528459472737691 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G000082P04AtanMagnitude) = q11EdgeS001G000082P04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G000082P04AtanIndex_exact : atIdx q11EdgeS001G000082P04AtanReduced = q11EdgeS001G000082P04AtanIndex := by
  have hBridge1 : q11EdgeS001G000082P04AtanReduced = N3.frac (88946765925000000000) (2069413528459472737691) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (2069413528459472737691 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2069413528459472737690 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (88946765925000000000 : Int) * 8 < (1 : Int) * 2069413528459472737691 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1357839401059472737690 rfl
  have hBridge13 : q11EdgeS001G000082P04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G000082P04AtanIndex]
theorem q11EdgeS001G000082P04AtanRatio_exact : (q11EdgeS001G000082P04AtanReduced - (q11EdgeS001G000082P04AtanIndex : Rat) / 4) / (1 + q11EdgeS001G000082P04AtanReduced * ((q11EdgeS001G000082P04AtanIndex : Rat) / 4)) = q11EdgeS001G000082P04AtanRatio := by
  have hBridge1 : q11EdgeS001G000082P04AtanReduced = N3.frac (88946765925000000000) (2069413528459472737691) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G000082P04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G000082P04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G000082P04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G000082P04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (2069413528459472737691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2069413528459472737691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((88946765925000000000 : Int) * 1 - (0 : Int) * 2069413528459472737691) * (2069413528459472737691 : Int) = (88946765925000000000 : Int) * 2069413528459472737691 * 1 := rfl
  have hBridge16 : (q11EdgeS001G000082P04AtanReduced - ((q11EdgeS001G000082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (88946765925000000000) (2069413528459472737691) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (2069413528459472737691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (88946765925000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 2069413528459472737691 * 1 := rfl
  have hBridge22 : (q11EdgeS001G000082P04AtanReduced * ((q11EdgeS001G000082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G000082P04AtanReduced * ((q11EdgeS001G000082P04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2069413528459472737691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2069413528459472737691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (88946765925000000000 : Int) * 1 * (2069413528459472737691 : Int) = (88946765925000000000 : Int) * 2069413528459472737691 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G000082P04AtanReduced - ((q11EdgeS001G000082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G000082P04AtanReduced * ((q11EdgeS001G000082P04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (88946765925000000000) (2069413528459472737691) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G000082P04AtanRatio = N3.frac (88946765925000000000) (2069413528459472737691) := rfl
  have hInt35 : (2069413528459472737691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (2069413528459472737691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (88946765925000000000 : Int) * 2069413528459472737691 = (88946765925000000000 : Int) * 2069413528459472737691 := rfl
  have hBridge38 : ((q11EdgeS001G000082P04AtanReduced - ((q11EdgeS001G000082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G000082P04AtanReduced * ((q11EdgeS001G000082P04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G000082P04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G000082P04AtanDown_exact : rdn q11EdgeS001G000082P04AtanRatio = q11EdgeS001G000082P04AtanDown := by
  have hBridge1 : q11EdgeS001G000082P04AtanRatio = N3.frac (88946765925000000000) (2069413528459472737691) := rfl
  have hInt2 : 0 < (2069413528459472737691 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (47258801608 : Int) * 2069413528459472737691 ≤ (88946765925000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1230116353976406992872 rfl
  have hInt4 : (88946765925000000000 : Int) * 1099511627776 < ((47258801608 : Int)+1) * 2069413528459472737691 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 839297174483065744818 rfl
  have hBridge5 : (rdn q11EdgeS001G000082P04AtanRatio) = N3.frac (47258801608) 1099511627776 := root129_rdn_cert (47258801608 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G000082P04AtanDown = N3.frac (5907350201) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (47258801608 : Int) * 137438953472 = (5907350201 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G000082P04AtanRatio) = q11EdgeS001G000082P04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G000082P04AtanUp_exact : rup q11EdgeS001G000082P04AtanRatio = q11EdgeS001G000082P04AtanUp := by
  have hBridge1 : q11EdgeS001G000082P04AtanRatio = N3.frac (88946765925000000000) (2069413528459472737691) := rfl
  have hInt2 : 0 < (2069413528459472737691 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((47258801609 : Int)-1) * 2069413528459472737691 < (88946765925000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1230116353976406992871 rfl
  have hInt4 : (88946765925000000000 : Int) * 1099511627776 ≤ (47258801609 : Int) * 2069413528459472737691 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 839297174483065744819 rfl
  have hBridge5 : (rup q11EdgeS001G000082P04AtanRatio) = N3.frac (47258801609) 1099511627776 := root129_rup_cert (47258801609 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G000082P04AtanUp = N3.frac (47258801609) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (47258801609 : Int) * 1099511627776 = (47258801609 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G000082P04AtanRatio) = q11EdgeS001G000082P04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G000082P04AtanH0 : Rat := ((8327879009746331775408428644296726645146218015393726494967320916732201018663360250293606154723849827045878657255157 : Rat) / (3465 * 2 ^ 370))
def q11EdgeS001G000082P04AtanH1 : Rat := ((146885753035287225857200869643228340296199814185890725014623401045696866642699524542671847803 : Rat) / (3465 * 2 ^ 296))
def q11EdgeS001G000082P04AtanH2 : Rat := ((4664656066189928226293495284253422453347120335633581146984750219379477 : Rat) / (3465 * 2 ^ 222))
def q11EdgeS001G000082P04AtanH3 : Rat := ((35273700127323445759458186848821718569158863839 : Rat) / (693 * 2 ^ 148))
def q11EdgeS001G000082P04AtanH4 : Rat := ((207470054168689096739015 : Rat) / (99 * 2 ^ 74))
def q11EdgeS001G000082P04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G000082P04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G000082P04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G000082P04AtanP1 : Rat := ((34896786397254740401 : Rat) / (1 * 2 ^ 74))
def q11EdgeS001G000082P04AtanP2 : Rat := ((1217785700855623484329831143065901640801 : Rat) / (1 * 2 ^ 148))
def q11EdgeS001G000082P04AtanP3 : Rat := ((42496807480389852086683021664152315654891213137401204701201 : Rat) / (1 * 2 ^ 222))
def q11EdgeS001G000082P04AtanP4 : Rat := ((1483002013208422088334176445817339151180275681343095617394281557346264027921601 : Rat) / (1 * 2 ^ 296))
def q11EdgeS001G000082P04AtanP5 : Rat := ((51752004481633058785542941723955833967455634639528308881310969632145443807370245753586220835302001 : Rat) / (1 * 2 ^ 370))
def q11EdgeS001G000082P04AtanP6 : Rat := ((1805978646025318888547041271541791457801776472040852557183529864441210235192357433202107108370741946967339783690842401 : Rat) / (1 * 2 ^ 444))
theorem q11EdgeS001G000082P04AtanH6_exact : hsum (-q11EdgeS001G000082P04AtanDown ^ 2) 6 0 = q11EdgeS001G000082P04AtanH6 := by
  have hBridge1 : q11EdgeS001G000082P04AtanDown = N3.frac (5907350201) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5907350201 : Int) * (5907350201 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (34896786397254740401 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G000082P04AtanDown * q11EdgeS001G000082P04AtanDown) = N3.frac (34896786397254740401) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G000082P04AtanDown ^ 2) = (q11EdgeS001G000082P04AtanDown * q11EdgeS001G000082P04AtanDown) := pow_two q11EdgeS001G000082P04AtanDown
  have hBridge8 : (q11EdgeS001G000082P04AtanDown ^ 2) = N3.frac (34896786397254740401) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G000082P04AtanDown ^ 2)) = N3.frac (-34896786397254740401) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (34896786397254740401) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G000082P04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G000082P04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G000082P04AtanH5_exact : hsum (-q11EdgeS001G000082P04AtanDown ^ 2) 5 1 = q11EdgeS001G000082P04AtanH5 := by
  have hBridge1 : q11EdgeS001G000082P04AtanDown = N3.frac (5907350201) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5907350201 : Int) * (5907350201 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (34896786397254740401 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G000082P04AtanDown * q11EdgeS001G000082P04AtanDown) = N3.frac (34896786397254740401) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G000082P04AtanDown ^ 2) = (q11EdgeS001G000082P04AtanDown * q11EdgeS001G000082P04AtanDown) := pow_two q11EdgeS001G000082P04AtanDown
  have hBridge8 : (q11EdgeS001G000082P04AtanDown ^ 2) = N3.frac (34896786397254740401) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G000082P04AtanDown ^ 2)) = N3.frac (-34896786397254740401) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (34896786397254740401) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G000082P04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G000082P04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-34896786397254740401 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G000082P04AtanDown ^ 2)) * q11EdgeS001G000082P04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G000082P04AtanDown ^ 2)) * q11EdgeS001G000082P04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G000082P04AtanDown ^ 2)) * q11EdgeS001G000082P04AtanH6)) = q11EdgeS001G000082P04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G000082P04AtanDown ^ 2) 5 0 q11EdgeS001G000082P04AtanH6 q11EdgeS001G000082P04AtanH5 q11EdgeS001G000082P04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_b435589bebcb11fe : q11EdgeS001G000082P04AtanH4 = N3.frac (207470054168689096739015) (((99 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS001G000082P04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G000082P04AtanH4_exact : hsum (-q11EdgeS001G000082P04AtanDown ^ 2) 4 2 = q11EdgeS001G000082P04AtanH4 := by
  have hBridge1 : q11EdgeS001G000082P04AtanDown = N3.frac (5907350201) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5907350201 : Int) * (5907350201 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (34896786397254740401 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G000082P04AtanDown * q11EdgeS001G000082P04AtanDown) = N3.frac (34896786397254740401) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G000082P04AtanDown ^ 2) = (q11EdgeS001G000082P04AtanDown * q11EdgeS001G000082P04AtanDown) := pow_two q11EdgeS001G000082P04AtanDown
  have hBridge8 : (q11EdgeS001G000082P04AtanDown ^ 2) = N3.frac (34896786397254740401) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G000082P04AtanDown ^ 2)) = N3.frac (-34896786397254740401) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (34896786397254740401) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G000082P04AtanH4 = N3.frac (207470054168689096739015) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_b435589bebcb11fe
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G000082P04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-34896786397254740401 : Int) * (1 : Int) * (((11 * 2 ^ 74 : Nat) : Int) : Int) = (-34896786397254740401 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G000082P04AtanDown ^ 2)) * q11EdgeS001G000082P04AtanH5) = N3.frac (-34896786397254740401) (((11 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 74 : Nat) : Int) + (-34896786397254740401 : Int) * 9) * (((99 * 2 ^ 74 : Nat) : Int) : Int) = (207470054168689096739015 : Int) * 9 * ((11 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G000082P04AtanDown ^ 2)) * q11EdgeS001G000082P04AtanH5)) = N3.frac (207470054168689096739015) (((99 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (207470054168689096739015 : Int) * ((99 * 2 ^ 74 : Nat) : Int) = (207470054168689096739015 : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G000082P04AtanDown ^ 2)) * q11EdgeS001G000082P04AtanH5)) = q11EdgeS001G000082P04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G000082P04AtanDown ^ 2) 4 1 q11EdgeS001G000082P04AtanH5 q11EdgeS001G000082P04AtanH4 q11EdgeS001G000082P04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_b2bc40fc87c600b3 : q11EdgeS001G000082P04AtanH3 = N3.frac (35273700127323445759458186848821718569158863839) (((693 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS001G000082P04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G000082P04AtanH3_exact : hsum (-q11EdgeS001G000082P04AtanDown ^ 2) 3 3 = q11EdgeS001G000082P04AtanH3 := by
  have hBridge1 : q11EdgeS001G000082P04AtanDown = N3.frac (5907350201) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5907350201 : Int) * (5907350201 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (34896786397254740401 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G000082P04AtanDown * q11EdgeS001G000082P04AtanDown) = N3.frac (34896786397254740401) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G000082P04AtanDown ^ 2) = (q11EdgeS001G000082P04AtanDown * q11EdgeS001G000082P04AtanDown) := pow_two q11EdgeS001G000082P04AtanDown
  have hBridge8 : (q11EdgeS001G000082P04AtanDown ^ 2) = N3.frac (34896786397254740401) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G000082P04AtanDown ^ 2)) = N3.frac (-34896786397254740401) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (34896786397254740401) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G000082P04AtanH3 = N3.frac (35273700127323445759458186848821718569158863839) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_b2bc40fc87c600b3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G000082P04AtanH4 = N3.frac (207470054168689096739015) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_b435589bebcb11fe
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-34896786397254740401 : Int) * (207470054168689096739015 : Int) * (((99 * 2 ^ 148 : Nat) : Int) : Int) = (-7240038164151613819198699293326579473445015 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G000082P04AtanDown ^ 2)) * q11EdgeS001G000082P04AtanH4) = N3.frac (-7240038164151613819198699293326579473445015) (((99 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 148 : Nat) : Int) + (-7240038164151613819198699293326579473445015 : Int) * 7) * (((693 * 2 ^ 148 : Nat) : Int) : Int) = (35273700127323445759458186848821718569158863839 : Int) * 7 * ((99 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G000082P04AtanDown ^ 2)) * q11EdgeS001G000082P04AtanH4)) = N3.frac (35273700127323445759458186848821718569158863839) (((693 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (35273700127323445759458186848821718569158863839 : Int) * ((693 * 2 ^ 148 : Nat) : Int) = (35273700127323445759458186848821718569158863839 : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G000082P04AtanDown ^ 2)) * q11EdgeS001G000082P04AtanH4)) = q11EdgeS001G000082P04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G000082P04AtanDown ^ 2) 3 2 q11EdgeS001G000082P04AtanH4 q11EdgeS001G000082P04AtanH3 q11EdgeS001G000082P04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_5044fe5b5ceb8b3a : q11EdgeS001G000082P04AtanH2 = N3.frac (4664656066189928226293495284253422453347120335633581146984750219379477) (((3465 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS001G000082P04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G000082P04AtanH2_exact : hsum (-q11EdgeS001G000082P04AtanDown ^ 2) 2 4 = q11EdgeS001G000082P04AtanH2 := by
  have hBridge1 : q11EdgeS001G000082P04AtanDown = N3.frac (5907350201) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5907350201 : Int) * (5907350201 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (34896786397254740401 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G000082P04AtanDown * q11EdgeS001G000082P04AtanDown) = N3.frac (34896786397254740401) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G000082P04AtanDown ^ 2) = (q11EdgeS001G000082P04AtanDown * q11EdgeS001G000082P04AtanDown) := pow_two q11EdgeS001G000082P04AtanDown
  have hBridge8 : (q11EdgeS001G000082P04AtanDown ^ 2) = N3.frac (34896786397254740401) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G000082P04AtanDown ^ 2)) = N3.frac (-34896786397254740401) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (34896786397254740401) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G000082P04AtanH2 = N3.frac (4664656066189928226293495284253422453347120335633581146984750219379477) (((3465 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_5044fe5b5ceb8b3a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G000082P04AtanH3 = N3.frac (35273700127323445759458186848821718569158863839) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_b2bc40fc87c600b3
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-34896786397254740401 : Int) * (35273700127323445759458186848821718569158863839 : Int) * (((693 * 2 ^ 222 : Nat) : Int) : Int) = (-1230938778784023626513015914545712172102987114314607073290051259439 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G000082P04AtanDown ^ 2)) * q11EdgeS001G000082P04AtanH3) = N3.frac (-1230938778784023626513015914545712172102987114314607073290051259439) (((693 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 222 : Nat) : Int) + (-1230938778784023626513015914545712172102987114314607073290051259439 : Int) * 5) * (((3465 * 2 ^ 222 : Nat) : Int) : Int) = (4664656066189928226293495284253422453347120335633581146984750219379477 : Int) * 5 * ((693 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G000082P04AtanDown ^ 2)) * q11EdgeS001G000082P04AtanH3)) = N3.frac (4664656066189928226293495284253422453347120335633581146984750219379477) (((3465 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (4664656066189928226293495284253422453347120335633581146984750219379477 : Int) * ((3465 * 2 ^ 222 : Nat) : Int) = (4664656066189928226293495284253422453347120335633581146984750219379477 : Int) * ((3465 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G000082P04AtanDown ^ 2)) * q11EdgeS001G000082P04AtanH3)) = q11EdgeS001G000082P04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G000082P04AtanDown ^ 2) 2 3 q11EdgeS001G000082P04AtanH3 q11EdgeS001G000082P04AtanH2 q11EdgeS001G000082P04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_bc6c85061e90848f : q11EdgeS001G000082P04AtanH1 = N3.frac (146885753035287225857200869643228340296199814185890725014623401045696866642699524542671847803) (((3465 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS001G000082P04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G000082P04AtanH1_exact : hsum (-q11EdgeS001G000082P04AtanDown ^ 2) 1 5 = q11EdgeS001G000082P04AtanH1 := by
  have hBridge1 : q11EdgeS001G000082P04AtanDown = N3.frac (5907350201) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5907350201 : Int) * (5907350201 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (34896786397254740401 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G000082P04AtanDown * q11EdgeS001G000082P04AtanDown) = N3.frac (34896786397254740401) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G000082P04AtanDown ^ 2) = (q11EdgeS001G000082P04AtanDown * q11EdgeS001G000082P04AtanDown) := pow_two q11EdgeS001G000082P04AtanDown
  have hBridge8 : (q11EdgeS001G000082P04AtanDown ^ 2) = N3.frac (34896786397254740401) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G000082P04AtanDown ^ 2)) = N3.frac (-34896786397254740401) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (34896786397254740401) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G000082P04AtanH1 = N3.frac (146885753035287225857200869643228340296199814185890725014623401045696866642699524542671847803) (((3465 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_bc6c85061e90848f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G000082P04AtanH2 = N3.frac (4664656066189928226293495284253422453347120335633581146984750219379477) (((3465 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_5044fe5b5ceb8b3a
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-34896786397254740401 : Int) * (4664656066189928226293495284253422453347120335633581146984750219379477 : Int) * (((3465 * 2 ^ 296 : Nat) : Int) : Int) = (-162781506358488495302553488823645704703060481869048078172987642072533433966343934942150277 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((3465 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G000082P04AtanDown ^ 2)) * q11EdgeS001G000082P04AtanH2) = N3.frac (-162781506358488495302553488823645704703060481869048078172987642072533433966343934942150277) (((3465 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) + (-162781506358488495302553488823645704703060481869048078172987642072533433966343934942150277 : Int) * 3) * (((3465 * 2 ^ 296 : Nat) : Int) : Int) = (146885753035287225857200869643228340296199814185890725014623401045696866642699524542671847803 : Int) * 3 * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G000082P04AtanDown ^ 2)) * q11EdgeS001G000082P04AtanH2)) = N3.frac (146885753035287225857200869643228340296199814185890725014623401045696866642699524542671847803) (((3465 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (146885753035287225857200869643228340296199814185890725014623401045696866642699524542671847803 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) = (146885753035287225857200869643228340296199814185890725014623401045696866642699524542671847803 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G000082P04AtanDown ^ 2)) * q11EdgeS001G000082P04AtanH2)) = q11EdgeS001G000082P04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G000082P04AtanDown ^ 2) 1 4 q11EdgeS001G000082P04AtanH2 q11EdgeS001G000082P04AtanH1 q11EdgeS001G000082P04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_8677e4cc1aac6eb4 : q11EdgeS001G000082P04AtanH0 = N3.frac (8327879009746331775408428644296726645146218015393726494967320916732201018663360250293606154723849827045878657255157) (((3465 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS001G000082P04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G000082P04AtanH0_exact : hsum (-q11EdgeS001G000082P04AtanDown ^ 2) 0 6 = q11EdgeS001G000082P04AtanH0 := by
  have hBridge1 : q11EdgeS001G000082P04AtanDown = N3.frac (5907350201) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5907350201 : Int) * (5907350201 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (34896786397254740401 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G000082P04AtanDown * q11EdgeS001G000082P04AtanDown) = N3.frac (34896786397254740401) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G000082P04AtanDown ^ 2) = (q11EdgeS001G000082P04AtanDown * q11EdgeS001G000082P04AtanDown) := pow_two q11EdgeS001G000082P04AtanDown
  have hBridge8 : (q11EdgeS001G000082P04AtanDown ^ 2) = N3.frac (34896786397254740401) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G000082P04AtanDown ^ 2)) = N3.frac (-34896786397254740401) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (34896786397254740401) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G000082P04AtanH0 = N3.frac (8327879009746331775408428644296726645146218015393726494967320916732201018663360250293606154723849827045878657255157) (((3465 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_8677e4cc1aac6eb4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G000082P04AtanH1 = N3.frac (146885753035287225857200869643228340296199814185890725014623401045696866642699524542671847803) (((3465 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_bc6c85061e90848f
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-34896786397254740401 : Int) * (146885753035287225857200869643228340296199814185890725014623401045696866642699524542671847803 : Int) * (((3465 * 2 ^ 370 : Nat) : Int) : Int) = (-5125840748472330459910830007327421907083777340817737481460616819521755887288844466552083385051094303911747189003 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G000082P04AtanDown ^ 2)) * q11EdgeS001G000082P04AtanH1) = N3.frac (-5125840748472330459910830007327421907083777340817737481460616819521755887288844466552083385051094303911747189003) (((3465 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) + (-5125840748472330459910830007327421907083777340817737481460616819521755887288844466552083385051094303911747189003 : Int) * 1) * (((3465 * 2 ^ 370 : Nat) : Int) : Int) = (8327879009746331775408428644296726645146218015393726494967320916732201018663360250293606154723849827045878657255157 : Int) * 1 * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G000082P04AtanDown ^ 2)) * q11EdgeS001G000082P04AtanH1)) = N3.frac (8327879009746331775408428644296726645146218015393726494967320916732201018663360250293606154723849827045878657255157) (((3465 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8327879009746331775408428644296726645146218015393726494967320916732201018663360250293606154723849827045878657255157 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) = (8327879009746331775408428644296726645146218015393726494967320916732201018663360250293606154723849827045878657255157 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G000082P04AtanDown ^ 2)) * q11EdgeS001G000082P04AtanH1)) = q11EdgeS001G000082P04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G000082P04AtanDown ^ 2) 0 5 q11EdgeS001G000082P04AtanH1 q11EdgeS001G000082P04AtanH0 q11EdgeS001G000082P04AtanH1_exact hBridge33
theorem q11EdgeS001G000082P04AtanP0_exact : (q11EdgeS001G000082P04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G000082P04AtanP0 := by
  have hBridge1 : q11EdgeS001G000082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G000082P04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_368b31484f1080c8 : q11EdgeS001G000082P04AtanP1 = N3.frac (34896786397254740401) (((1 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS001G000082P04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G000082P04AtanP1_exact : (q11EdgeS001G000082P04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G000082P04AtanP1 := by
  have hBridge1 : q11EdgeS001G000082P04AtanP1 = N3.frac (34896786397254740401) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_368b31484f1080c8
  have hBridge2 : q11EdgeS001G000082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G000082P04AtanDown = N3.frac (5907350201) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5907350201 : Int) * (5907350201 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (34896786397254740401 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS001G000082P04AtanDown * q11EdgeS001G000082P04AtanDown) = N3.frac (34896786397254740401) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G000082P04AtanDown ^ 2) = (q11EdgeS001G000082P04AtanDown * q11EdgeS001G000082P04AtanDown) := pow_two q11EdgeS001G000082P04AtanDown
  have hBridge10 : (q11EdgeS001G000082P04AtanDown ^ 2) = N3.frac (34896786397254740401) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (34896786397254740401 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (34896786397254740401 : Int) * 1 * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G000082P04AtanP0 * (q11EdgeS001G000082P04AtanDown ^ 2)) = N3.frac (34896786397254740401) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (34896786397254740401 : Int) * ((1 * 2 ^ 74 : Nat) : Int) = (34896786397254740401 : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G000082P04AtanP0 * (q11EdgeS001G000082P04AtanDown ^ 2)) = q11EdgeS001G000082P04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G000082P04AtanDown ^ 2) 0 q11EdgeS001G000082P04AtanP0 q11EdgeS001G000082P04AtanP1 q11EdgeS001G000082P04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_1d5d428ee2b4aabf : q11EdgeS001G000082P04AtanP2 = N3.frac (1217785700855623484329831143065901640801) (((1 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS001G000082P04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G000082P04AtanP2_exact : (q11EdgeS001G000082P04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G000082P04AtanP2 := by
  have hBridge1 : q11EdgeS001G000082P04AtanP2 = N3.frac (1217785700855623484329831143065901640801) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_1d5d428ee2b4aabf
  have hBridge2 : q11EdgeS001G000082P04AtanP1 = N3.frac (34896786397254740401) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_368b31484f1080c8
  have hBridge3 : q11EdgeS001G000082P04AtanDown = N3.frac (5907350201) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5907350201 : Int) * (5907350201 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (34896786397254740401 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS001G000082P04AtanDown * q11EdgeS001G000082P04AtanDown) = N3.frac (34896786397254740401) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G000082P04AtanDown ^ 2) = (q11EdgeS001G000082P04AtanDown * q11EdgeS001G000082P04AtanDown) := pow_two q11EdgeS001G000082P04AtanDown
  have hBridge10 : (q11EdgeS001G000082P04AtanDown ^ 2) = N3.frac (34896786397254740401) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (34896786397254740401 : Int) * (34896786397254740401 : Int) * (((1 * 2 ^ 148 : Nat) : Int) : Int) = (1217785700855623484329831143065901640801 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G000082P04AtanP1 * (q11EdgeS001G000082P04AtanDown ^ 2)) = N3.frac (1217785700855623484329831143065901640801) (((1 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1217785700855623484329831143065901640801 : Int) * ((1 * 2 ^ 148 : Nat) : Int) = (1217785700855623484329831143065901640801 : Int) * ((1 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G000082P04AtanP1 * (q11EdgeS001G000082P04AtanDown ^ 2)) = q11EdgeS001G000082P04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G000082P04AtanDown ^ 2) 1 q11EdgeS001G000082P04AtanP1 q11EdgeS001G000082P04AtanP2 q11EdgeS001G000082P04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_25dde4c6e0564b37 : q11EdgeS001G000082P04AtanP3 = N3.frac (42496807480389852086683021664152315654891213137401204701201) (((1 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS001G000082P04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G000082P04AtanP3_exact : (q11EdgeS001G000082P04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G000082P04AtanP3 := by
  have hBridge1 : q11EdgeS001G000082P04AtanP3 = N3.frac (42496807480389852086683021664152315654891213137401204701201) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_25dde4c6e0564b37
  have hBridge2 : q11EdgeS001G000082P04AtanP2 = N3.frac (1217785700855623484329831143065901640801) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_1d5d428ee2b4aabf
  have hBridge3 : q11EdgeS001G000082P04AtanDown = N3.frac (5907350201) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5907350201 : Int) * (5907350201 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (34896786397254740401 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS001G000082P04AtanDown * q11EdgeS001G000082P04AtanDown) = N3.frac (34896786397254740401) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G000082P04AtanDown ^ 2) = (q11EdgeS001G000082P04AtanDown * q11EdgeS001G000082P04AtanDown) := pow_two q11EdgeS001G000082P04AtanDown
  have hBridge10 : (q11EdgeS001G000082P04AtanDown ^ 2) = N3.frac (34896786397254740401) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1217785700855623484329831143065901640801 : Int) * (34896786397254740401 : Int) * (((1 * 2 ^ 222 : Nat) : Int) : Int) = (42496807480389852086683021664152315654891213137401204701201 : Int) * ((1 * 2 ^ 148 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G000082P04AtanP2 * (q11EdgeS001G000082P04AtanDown ^ 2)) = N3.frac (42496807480389852086683021664152315654891213137401204701201) (((1 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (42496807480389852086683021664152315654891213137401204701201 : Int) * ((1 * 2 ^ 222 : Nat) : Int) = (42496807480389852086683021664152315654891213137401204701201 : Int) * ((1 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G000082P04AtanP2 * (q11EdgeS001G000082P04AtanDown ^ 2)) = q11EdgeS001G000082P04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G000082P04AtanDown ^ 2) 2 q11EdgeS001G000082P04AtanP2 q11EdgeS001G000082P04AtanP3 q11EdgeS001G000082P04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_f487911f7bc2b318 : q11EdgeS001G000082P04AtanP4 = N3.frac (1483002013208422088334176445817339151180275681343095617394281557346264027921601) (((1 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS001G000082P04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G000082P04AtanP4_exact : (q11EdgeS001G000082P04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G000082P04AtanP4 := by
  have hBridge1 : q11EdgeS001G000082P04AtanP4 = N3.frac (1483002013208422088334176445817339151180275681343095617394281557346264027921601) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_f487911f7bc2b318
  have hBridge2 : q11EdgeS001G000082P04AtanP3 = N3.frac (42496807480389852086683021664152315654891213137401204701201) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_25dde4c6e0564b37
  have hBridge3 : q11EdgeS001G000082P04AtanDown = N3.frac (5907350201) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5907350201 : Int) * (5907350201 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (34896786397254740401 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS001G000082P04AtanDown * q11EdgeS001G000082P04AtanDown) = N3.frac (34896786397254740401) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G000082P04AtanDown ^ 2) = (q11EdgeS001G000082P04AtanDown * q11EdgeS001G000082P04AtanDown) := pow_two q11EdgeS001G000082P04AtanDown
  have hBridge10 : (q11EdgeS001G000082P04AtanDown ^ 2) = N3.frac (34896786397254740401) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (42496807480389852086683021664152315654891213137401204701201 : Int) * (34896786397254740401 : Int) * (((1 * 2 ^ 296 : Nat) : Int) : Int) = (1483002013208422088334176445817339151180275681343095617394281557346264027921601 : Int) * ((1 * 2 ^ 222 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G000082P04AtanP3 * (q11EdgeS001G000082P04AtanDown ^ 2)) = N3.frac (1483002013208422088334176445817339151180275681343095617394281557346264027921601) (((1 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1483002013208422088334176445817339151180275681343095617394281557346264027921601 : Int) * ((1 * 2 ^ 296 : Nat) : Int) = (1483002013208422088334176445817339151180275681343095617394281557346264027921601 : Int) * ((1 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G000082P04AtanP3 * (q11EdgeS001G000082P04AtanDown ^ 2)) = q11EdgeS001G000082P04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G000082P04AtanDown ^ 2) 3 q11EdgeS001G000082P04AtanP3 q11EdgeS001G000082P04AtanP4 q11EdgeS001G000082P04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_3affde8770e6412b : q11EdgeS001G000082P04AtanP5 = N3.frac (51752004481633058785542941723955833967455634639528308881310969632145443807370245753586220835302001) (((1 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS001G000082P04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G000082P04AtanP5_exact : (q11EdgeS001G000082P04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G000082P04AtanP5 := by
  have hBridge1 : q11EdgeS001G000082P04AtanP5 = N3.frac (51752004481633058785542941723955833967455634639528308881310969632145443807370245753586220835302001) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_3affde8770e6412b
  have hBridge2 : q11EdgeS001G000082P04AtanP4 = N3.frac (1483002013208422088334176445817339151180275681343095617394281557346264027921601) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_f487911f7bc2b318
  have hBridge3 : q11EdgeS001G000082P04AtanDown = N3.frac (5907350201) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5907350201 : Int) * (5907350201 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (34896786397254740401 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS001G000082P04AtanDown * q11EdgeS001G000082P04AtanDown) = N3.frac (34896786397254740401) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G000082P04AtanDown ^ 2) = (q11EdgeS001G000082P04AtanDown * q11EdgeS001G000082P04AtanDown) := pow_two q11EdgeS001G000082P04AtanDown
  have hBridge10 : (q11EdgeS001G000082P04AtanDown ^ 2) = N3.frac (34896786397254740401) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1483002013208422088334176445817339151180275681343095617394281557346264027921601 : Int) * (34896786397254740401 : Int) * (((1 * 2 ^ 370 : Nat) : Int) : Int) = (51752004481633058785542941723955833967455634639528308881310969632145443807370245753586220835302001 : Int) * ((1 * 2 ^ 296 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G000082P04AtanP4 * (q11EdgeS001G000082P04AtanDown ^ 2)) = N3.frac (51752004481633058785542941723955833967455634639528308881310969632145443807370245753586220835302001) (((1 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (51752004481633058785542941723955833967455634639528308881310969632145443807370245753586220835302001 : Int) * ((1 * 2 ^ 370 : Nat) : Int) = (51752004481633058785542941723955833967455634639528308881310969632145443807370245753586220835302001 : Int) * ((1 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G000082P04AtanP4 * (q11EdgeS001G000082P04AtanDown ^ 2)) = q11EdgeS001G000082P04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G000082P04AtanDown ^ 2) 4 q11EdgeS001G000082P04AtanP4 q11EdgeS001G000082P04AtanP5 q11EdgeS001G000082P04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_09774453c8eecafa : q11EdgeS001G000082P04AtanP6 = N3.frac (1805978646025318888547041271541791457801776472040852557183529864441210235192357433202107108370741946967339783690842401) (((1 * 2 ^ 444 : Nat) : Int)) := by simp only [q11EdgeS001G000082P04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G000082P04AtanP6_exact : (q11EdgeS001G000082P04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G000082P04AtanP6 := by
  have hBridge1 : q11EdgeS001G000082P04AtanP6 = N3.frac (1805978646025318888547041271541791457801776472040852557183529864441210235192357433202107108370741946967339783690842401) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_09774453c8eecafa
  have hBridge2 : q11EdgeS001G000082P04AtanP5 = N3.frac (51752004481633058785542941723955833967455634639528308881310969632145443807370245753586220835302001) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_3affde8770e6412b
  have hBridge3 : q11EdgeS001G000082P04AtanDown = N3.frac (5907350201) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5907350201 : Int) * (5907350201 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (34896786397254740401 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS001G000082P04AtanDown * q11EdgeS001G000082P04AtanDown) = N3.frac (34896786397254740401) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G000082P04AtanDown ^ 2) = (q11EdgeS001G000082P04AtanDown * q11EdgeS001G000082P04AtanDown) := pow_two q11EdgeS001G000082P04AtanDown
  have hBridge10 : (q11EdgeS001G000082P04AtanDown ^ 2) = N3.frac (34896786397254740401) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (51752004481633058785542941723955833967455634639528308881310969632145443807370245753586220835302001 : Int) * (34896786397254740401 : Int) * (((1 * 2 ^ 444 : Nat) : Int) : Int) = (1805978646025318888547041271541791457801776472040852557183529864441210235192357433202107108370741946967339783690842401 : Int) * ((1 * 2 ^ 370 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G000082P04AtanP5 * (q11EdgeS001G000082P04AtanDown ^ 2)) = N3.frac (1805978646025318888547041271541791457801776472040852557183529864441210235192357433202107108370741946967339783690842401) (((1 * 2 ^ 444 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1805978646025318888547041271541791457801776472040852557183529864441210235192357433202107108370741946967339783690842401 : Int) * ((1 * 2 ^ 444 : Nat) : Int) = (1805978646025318888547041271541791457801776472040852557183529864441210235192357433202107108370741946967339783690842401 : Int) * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G000082P04AtanP5 * (q11EdgeS001G000082P04AtanDown ^ 2)) = q11EdgeS001G000082P04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G000082P04AtanDown ^ 2) 5 q11EdgeS001G000082P04AtanP5 q11EdgeS001G000082P04AtanP6 q11EdgeS001G000082P04AtanP5_exact hBridge19
def q11EdgeS001G000082P04AtanSeries : QI := ⟨((12080645934178345246511812206511476710797300864884288612547565832245899338635599156237210614100388273402446927000077395695272449276699842234230240479 : Rat) / (45045 * 2 ^ 481)), ((12080645934434130088694036519231353542977041799633141978102740036723654999037351829936566664316703278574129684805048800222434465945900908165916265249 : Rat) / (45045 * 2 ^ 481))⟩
def q11EdgeS001G000082P04AtanShifted : QI := ⟨((12080645934178345246511812206511476710797300864884288612547565832245899338635599156237210614100388273402446927000077395695272449276699842234230240479 : Rat) / (45045 * 2 ^ 481)), ((12080645934434130088694036519231353542977041799633141978102740036723654999037351829936566664316703278574129684805048800222434465945900908165916265249 : Rat) / (45045 * 2 ^ 481))⟩
def q11EdgeS001G000082P04AtanPositive : QI := ⟨((8195638368813247074423578569987847611008109410186924099888066626530504432947481160585895006577542436802093832949738917476907679276900178910383904182209579791919139 : Rat) / (859165191650390625 * 2 ^ 481)), ((8195638368818125783140703813121577841965247117075298144840070682275461248959029392209785020271689135348596416299537527457225864278136878571923755664881992819038173 : Rat) / (859165191650390625 * 2 ^ 481))⟩
def q11EdgeS001G000082P04AtanValue : QI := ⟨((839939547323 : Rat) / 549755813888), ((209984886831 : Rat) / 137438953472)⟩
private theorem root158SharedFracBridge_e850d7620de3163d : q11EdgeS001G000082P04AtanSeries.lo = N3.frac (12080645934178345246511812206511476710797300864884288612547565832245899338635599156237210614100388273402446927000077395695272449276699842234230240479) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS001G000082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ca125941176a7287 : q11EdgeS001G000082P04AtanSeries.hi = N3.frac (12080645934434130088694036519231353542977041799633141978102740036723654999037351829936566664316703278574129684805048800222434465945900908165916265249) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS001G000082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G000082P04AtanSeries_exact : atser q11EdgeS001G000082P04AtanRatio = q11EdgeS001G000082P04AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G000082P04AtanRatio q11EdgeS001G000082P04AtanDown q11EdgeS001G000082P04AtanUp q11EdgeS001G000082P04AtanH0 q11EdgeS001G000082P04AtanP6 q11EdgeS001G000082P04AtanSeries
    q11EdgeS001G000082P04AtanDown_exact q11EdgeS001G000082P04AtanUp_exact q11EdgeS001G000082P04AtanH0_exact q11EdgeS001G000082P04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G000082P04AtanDown = N3.frac (5907350201) (137438953472) := rfl
  have hBridge5 : q11EdgeS001G000082P04AtanUp = N3.frac (47258801609) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G000082P04AtanH0 = N3.frac (8327879009746331775408428644296726645146218015393726494967320916732201018663360250293606154723849827045878657255157) (((3465 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_8677e4cc1aac6eb4
  have hBridge7 : q11EdgeS001G000082P04AtanP6 = N3.frac (1805978646025318888547041271541791457801776472040852557183529864441210235192357433202107108370741946967339783690842401) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_09774453c8eecafa
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt10 : (0 : Int) * 137438953472 ≤ (5907350201 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5907350201 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G000082P04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (5907350201 : Int) * (8327879009746331775408428644296726645146218015393726494967320916732201018663360250293606154723849827045878657255157 : Int) * (((3465 * 2 ^ 407 : Nat) : Int) : Int) = (49195697742128673972471667808980425650846566667625951304184228705889471950773405925907344627122771375293286522157861812236557 : Int) * 137438953472 * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G000082P04AtanDown * q11EdgeS001G000082P04AtanH0) = N3.frac (49195697742128673972471667808980425650846566667625951304184228705889471950773405925907344627122771375293286522157861812236557) (((3465 * 2 ^ 407 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (5907350201 : Int) * (1805978646025318888547041271541791457801776472040852557183529864441210235192357433202107108370741946967339783690842401 : Int) * (((1 * 2 ^ 481 : Nat) : Int) : Int) = (10668548317599375387347460853397697348145407260267601233889489138596286035546829956690311500257431222936646011621394379406672601 : Int) * 137438953472 * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G000082P04AtanDown * q11EdgeS001G000082P04AtanP6) = N3.frac (10668548317599375387347460853397697348145407260267601233889489138596286035546829956690311500257431222936646011621394379406672601) (((1 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (10668548317599375387347460853397697348145407260267601233889489138596286035546829956690311500257431222936646011621394379406672601 : Int) * 1 * (((13 * 2 ^ 481 : Nat) : Int) : Int) = (10668548317599375387347460853397697348145407260267601233889489138596286035546829956690311500257431222936646011621394379406672601 : Int) * ((1 * 2 ^ 481 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G000082P04AtanDown * q11EdgeS001G000082P04AtanP6) / (13 : Rat)) = N3.frac (10668548317599375387347460853397697348145407260267601233889489138596286035546829956690311500257431222936646011621394379406672601) (((13 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((49195697742128673972471667808980425650846566667625951304184228705889471950773405925907344627122771375293286522157861812236557 : Int) * ((13 * 2 ^ 481 : Nat) : Int) - (10668548317599375387347460853397697348145407260267601233889489138596286035546829956690311500257431222936646011621394379406672601 : Int) * ((3465 * 2 ^ 407 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (12080645934178345246511812206511476710797300864884288612547565832245899338635599156237210614100388273402446927000077395695272449276699842234230240479 : Int) * ((3465 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G000082P04AtanDown * q11EdgeS001G000082P04AtanH0) - ((q11EdgeS001G000082P04AtanDown * q11EdgeS001G000082P04AtanP6) / (13 : Rat))) = N3.frac (12080645934178345246511812206511476710797300864884288612547565832245899338635599156237210614100388273402446927000077395695272449276699842234230240479) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((49195697742128673972471667808980425650846566667625951304184228705889471950773405925907344627122771375293286522157861812236557 : Int) * ((13 * 2 ^ 481 : Nat) : Int) + (10668548317599375387347460853397697348145407260267601233889489138596286035546829956690311500257431222936646011621394379406672601 : Int) * ((3465 * 2 ^ 407 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (12080645934178345320444852047475148145115204578930331235195238145900375889489758886709472840439919873266305623784075770646229309812962891522471365409 : Int) * ((3465 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G000082P04AtanDown * q11EdgeS001G000082P04AtanH0) + ((q11EdgeS001G000082P04AtanDown * q11EdgeS001G000082P04AtanP6) / (13 : Rat))) = N3.frac (12080645934178345320444852047475148145115204578930331235195238145900375889489758886709472840439919873266305623784075770646229309812962891522471365409) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((47258801609 : Int) * 137438953472 - (5907350201 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge43 : (q11EdgeS001G000082P04AtanUp - q11EdgeS001G000082P04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((12080645934178345320444852047475148145115204578930331235195238145900375889489758886709472840439919873266305623784075770646229309812962891522471365409 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 481 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (12080645934434130088694036519231353542977041799633141978102740036723654999037351829936566664316703278574129684805048800222434465945900908165916265249 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G000082P04AtanDown * q11EdgeS001G000082P04AtanH0) + ((q11EdgeS001G000082P04AtanDown * q11EdgeS001G000082P04AtanP6) / (13 : Rat))) + (q11EdgeS001G000082P04AtanUp - q11EdgeS001G000082P04AtanDown)) = N3.frac (12080645934434130088694036519231353542977041799633141978102740036723654999037351829936566664316703278574129684805048800222434465945900908165916265249) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G000082P04AtanSeries.lo = N3.frac (12080645934178345246511812206511476710797300864884288612547565832245899338635599156237210614100388273402446927000077395695272449276699842234230240479) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_e850d7620de3163d
  have hBridge52 : q11EdgeS001G000082P04AtanSeries.hi = N3.frac (12080645934434130088694036519231353542977041799633141978102740036723654999037351829936566664316703278574129684805048800222434465945900908165916265249) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_ca125941176a7287
  have hInt53 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (12080645934178345246511812206511476710797300864884288612547565832245899338635599156237210614100388273402446927000077395695272449276699842234230240479 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (12080645934178345246511812206511476710797300864884288612547565832245899338635599156237210614100388273402446927000077395695272449276699842234230240479 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G000082P04AtanDown * q11EdgeS001G000082P04AtanH0) - ((q11EdgeS001G000082P04AtanDown * q11EdgeS001G000082P04AtanP6) / (13 : Rat))) = q11EdgeS001G000082P04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (12080645934434130088694036519231353542977041799633141978102740036723654999037351829936566664316703278574129684805048800222434465945900908165916265249 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (12080645934434130088694036519231353542977041799633141978102740036723654999037351829936566664316703278574129684805048800222434465945900908165916265249 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G000082P04AtanDown * q11EdgeS001G000082P04AtanH0) + ((q11EdgeS001G000082P04AtanDown * q11EdgeS001G000082P04AtanP6) / (13 : Rat))) + (q11EdgeS001G000082P04AtanUp - q11EdgeS001G000082P04AtanDown)) = q11EdgeS001G000082P04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_9fbacd7fae836d25 : q11EdgeS001G000082P04AtanShifted.lo = N3.frac (12080645934178345246511812206511476710797300864884288612547565832245899338635599156237210614100388273402446927000077395695272449276699842234230240479) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS001G000082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_04f9092eca3c3062 : q11EdgeS001G000082P04AtanShifted.hi = N3.frac (12080645934434130088694036519231353542977041799633141978102740036723654999037351829936566664316703278574129684805048800222434465945900908165916265249) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS001G000082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G000082P04AtanShifted_exact : atanS q11EdgeS001G000082P04AtanReduced = q11EdgeS001G000082P04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G000082P04AtanReduced q11EdgeS001G000082P04AtanRatio q11EdgeS001G000082P04AtanIndex q11EdgeS001G000082P04AtanSeries q11EdgeS001G000082P04AtanShifted
    q11EdgeS001G000082P04AtanIndex_exact q11EdgeS001G000082P04AtanRatio_exact q11EdgeS001G000082P04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G000082P04AtanSeries.lo = N3.frac (12080645934178345246511812206511476710797300864884288612547565832245899338635599156237210614100388273402446927000077395695272449276699842234230240479) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_e850d7620de3163d
  have hBridge5 : q11EdgeS001G000082P04AtanSeries.hi = N3.frac (12080645934434130088694036519231353542977041799633141978102740036723654999037351829936566664316703278574129684805048800222434465945900908165916265249) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_ca125941176a7287
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) + (12080645934178345246511812206511476710797300864884288612547565832245899338635599156237210614100388273402446927000077395695272449276699842234230240479 : Int) * 1) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (12080645934178345246511812206511476710797300864884288612547565832245899338635599156237210614100388273402446927000077395695272449276699842234230240479 : Int) * 1 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G000082P04AtanSeries.lo) = N3.frac (12080645934178345246511812206511476710797300864884288612547565832245899338635599156237210614100388273402446927000077395695272449276699842234230240479) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) + (12080645934434130088694036519231353542977041799633141978102740036723654999037351829936566664316703278574129684805048800222434465945900908165916265249 : Int) * 1) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (12080645934434130088694036519231353542977041799633141978102740036723654999037351829936566664316703278574129684805048800222434465945900908165916265249 : Int) * 1 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G000082P04AtanSeries.hi) = N3.frac (12080645934434130088694036519231353542977041799633141978102740036723654999037351829936566664316703278574129684805048800222434465945900908165916265249) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G000082P04AtanShifted.lo = N3.frac (12080645934178345246511812206511476710797300864884288612547565832245899338635599156237210614100388273402446927000077395695272449276699842234230240479) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_9fbacd7fae836d25
  have hBridge17 : q11EdgeS001G000082P04AtanShifted.hi = N3.frac (12080645934434130088694036519231353542977041799633141978102740036723654999037351829936566664316703278574129684805048800222434465945900908165916265249) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_04f9092eca3c3062
  have hInt18 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (12080645934178345246511812206511476710797300864884288612547565832245899338635599156237210614100388273402446927000077395695272449276699842234230240479 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (12080645934178345246511812206511476710797300864884288612547565832245899338635599156237210614100388273402446927000077395695272449276699842234230240479 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G000082P04AtanSeries.lo) = q11EdgeS001G000082P04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (12080645934434130088694036519231353542977041799633141978102740036723654999037351829936566664316703278574129684805048800222434465945900908165916265249 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (12080645934434130088694036519231353542977041799633141978102740036723654999037351829936566664316703278574129684805048800222434465945900908165916265249 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G000082P04AtanSeries.hi) = q11EdgeS001G000082P04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G000082P04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_a6a35971ed2075cb : q11EdgeS001G000082P04AtanPositive.lo = N3.frac (8195638368813247074423578569987847611008109410186924099888066626530504432947481160585895006577542436802093832949738917476907679276900178910383904182209579791919139) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS001G000082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_387f057beec50602 : q11EdgeS001G000082P04AtanPositive.hi = N3.frac (8195638368818125783140703813121577841965247117075298144840070682275461248959029392209785020271689135348596416299537527457225864278136878571923755664881992819038173) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS001G000082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G000082P04AtanPositive_exact : atanP q11EdgeS001G000082P04AtanMagnitude = q11EdgeS001G000082P04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G000082P04AtanMagnitude q11EdgeS001G000082P04AtanReduced q11EdgeS001G000082P04AtanShifted q11EdgeS001G000082P04AtanPositive
    q11EdgeS001G000082P04AtanReduced_exact q11EdgeS001G000082P04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G000082P04AtanMagnitude = N3.frac (2069413528459472737691) (88946765925000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (88946765925000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 88946765924999999999 rfl
  have hInt7 : (1 : Int) * 88946765925000000000 < (2069413528459472737691 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1980466762534472737690 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G000082P04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G000082P04AtanShifted.lo = N3.frac (12080645934178345246511812206511476710797300864884288612547565832245899338635599156237210614100388273402446927000077395695272449276699842234230240479) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_9fbacd7fae836d25
  have hBridge24 : q11EdgeS001G000082P04AtanShifted.hi = N3.frac (12080645934434130088694036519231353542977041799633141978102740036723654999037351829936566664316703278574129684805048800222434465945900908165916265249) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_04f9092eca3c3062
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) - (12080645934434130088694036519231353542977041799633141978102740036723654999037351829936566664316703278574129684805048800222434465945900908165916265249 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) = (8195638368813247074423578569987847611008109410186924099888066626530504432947481160585895006577542436802093832949738917476907679276900178910383904182209579791919139 : Int) * 100000000000000000000 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G000082P04AtanShifted.hi) = N3.frac (8195638368813247074423578569987847611008109410186924099888066626530504432947481160585895006577542436802093832949738917476907679276900178910383904182209579791919139) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) - (12080645934178345246511812206511476710797300864884288612547565832245899338635599156237210614100388273402446927000077395695272449276699842234230240479 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) = (8195638368818125783140703813121577841965247117075298144840070682275461248959029392209785020271689135348596416299537527457225864278136878571923755664881992819038173 : Int) * 200000000000000000000 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G000082P04AtanShifted.lo) = N3.frac (8195638368818125783140703813121577841965247117075298144840070682275461248959029392209785020271689135348596416299537527457225864278136878571923755664881992819038173) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G000082P04AtanPositive.lo = N3.frac (8195638368813247074423578569987847611008109410186924099888066626530504432947481160585895006577542436802093832949738917476907679276900178910383904182209579791919139) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_a6a35971ed2075cb
  have hBridge46 : q11EdgeS001G000082P04AtanPositive.hi = N3.frac (8195638368818125783140703813121577841965247117075298144840070682275461248959029392209785020271689135348596416299537527457225864278136878571923755664881992819038173) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_387f057beec50602
  have hInt47 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (8195638368813247074423578569987847611008109410186924099888066626530504432947481160585895006577542436802093832949738917476907679276900178910383904182209579791919139 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) = (8195638368813247074423578569987847611008109410186924099888066626530504432947481160585895006577542436802093832949738917476907679276900178910383904182209579791919139 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G000082P04AtanShifted.hi) = q11EdgeS001G000082P04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (8195638368818125783140703813121577841965247117075298144840070682275461248959029392209785020271689135348596416299537527457225864278136878571923755664881992819038173 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) = (8195638368818125783140703813121577841965247117075298144840070682275461248959029392209785020271689135348596416299537527457225864278136878571923755664881992819038173 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G000082P04AtanShifted.lo) = q11EdgeS001G000082P04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G000082P04AtanValue_exact : atanI q11EdgeS001G000082P04AtanArgument = q11EdgeS001G000082P04AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G000082P04AtanArgument q11EdgeS001G000082P04AtanMagnitude q11EdgeS001G000082P04AtanPositive q11EdgeS001G000082P04AtanValue
    q11EdgeS001G000082P04AtanMagnitude_exact q11EdgeS001G000082P04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G000082P04AtanArgument = N3.frac (2069413528459472737691) (88946765925000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (88946765925000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 88946765924999999999 rfl
  have hInt7 : (0 : Int) * 88946765925000000000 ≤ (2069413528459472737691 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2069413528459472737691 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G000082P04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G000082P04AtanPositive.lo = N3.frac (8195638368813247074423578569987847611008109410186924099888066626530504432947481160585895006577542436802093832949738917476907679276900178910383904182209579791919139) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_a6a35971ed2075cb
  have hBridge10 : q11EdgeS001G000082P04AtanPositive.hi = N3.frac (8195638368818125783140703813121577841965247117075298144840070682275461248959029392209785020271689135348596416299537527457225864278136878571923755664881992819038173) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_387f057beec50602
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1679879094646 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) ≤ (8195638368813247074423578569987847611008109410186924099888066626530504432947481160585895006577542436802093832949738917476907679276900178910383904182209579791919139 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 3335127540859346356640789447245677658033653976257714900529791835791422186778784772040736740577342788646427849524406203137832334160253502320376377393967892858404864 rfl
  have hInt13 : (8195638368813247074423578569987847611008109410186924099888066626530504432947481160585895006577542436802093832949738917476907679276900178910383904182209579791919139 : Int) * 1099511627776 < ((1679879094646 : Int)+1) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2029067842173790776483907178121798852679755574841819152908422475668114173967077897267703979503795663536128459693571752807199940638084083572180422606032107141595135 rfl
  have hBridge14 : (rdn q11EdgeS001G000082P04AtanPositive.lo) = N3.frac (1679879094646) 1099511627776 := root129_rdn_cert (1679879094646 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1679879094648 : Int)-1) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) < (8195638368818125783140703813121577841965247117075298144840070682275461248959029392209785020271689135348596416299537527457225864278136878571923755664881992819038173 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 3335129120837546028743586312421107733944358520285555972582890600015421992750510868774463542697632987190056001548235160316472277291626282834251483411404597911093247 rfl
  have hInt17 : (8195638368818125783140703813121577841965247117075298144840070682275461248959029392209785020271689135348596416299537527457225864278136878571923755664881992819038173 : Int) * 1099511627776 ≤ (1679879094648 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2029066262195591104381110312946368776769051030813978080855323711444114367995351800533977177383505464992500307669742795628559997506711303058305316588595402088906752 rfl
  have hBridge18 : (rup q11EdgeS001G000082P04AtanPositive.hi) = N3.frac (1679879094648) 1099511627776 := root129_rup_cert (1679879094648 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G000082P04AtanValue.lo = N3.frac (839939547323) (549755813888) := rfl
  have hBridge20 : q11EdgeS001G000082P04AtanValue.hi = N3.frac (209984886831) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1679879094646 : Int) * 549755813888 = (839939547323 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G000082P04AtanPositive.lo) = q11EdgeS001G000082P04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1679879094648 : Int) * 137438953472 = (209984886831 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G000082P04AtanPositive.hi) = q11EdgeS001G000082P04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G000082P04 : EV := ⟨⟨((-782420607563 : Rat) / 1099511627776), ((-782420606285 : Rat) / 1099511627776)⟩, ⟨((554241251651 : Rat) / 1099511627776), ((554241252423 : Rat) / 1099511627776)⟩, ⟨((839939547323 : Rat) / 549755813888), ((209984886831 : Rat) / 137438953472)⟩⟩
theorem q11EdgeS001G000082P04AtU_exact : edge q11EdgeS001G000082P04U q11EdgeS001G000082Y = q11EdgeS001G000082P04 := by
  refine q11Edge082_exact q11EdgeS001G000082P04U q11EdgeS001G000082Y q11EdgeS001G000082P04LogArgument q11EdgeS001G000082P04AtanArgument q11EdgeS001G000082P04LogValue q11EdgeS001G000082P04AtanValue q11EdgeS001G000082P04
    q11EdgeS001G000082P04LogArgument_exact q11EdgeS001G000082P04AtanArgument_exact q11EdgeS001G000082P04LogValue_exact q11EdgeS001G000082P04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G000082P04U = N3.frac (2069413528459472737691) (1251206922395609045000) := rfl
  have hBridge5 : q11EdgeS001G000082Y = N3.frac (17789353185000000) (250241384479121809) := rfl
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
  have hInt17 : 0 < (1251206922395609045000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1251206922395609044999 rfl
  have hInt18 : (0 : Int) * 1251206922395609045000 ≤ (2069413528459472737691 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2069413528459472737691 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G000082P04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (250241384479121809 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250241384479121808 rfl
  have hInt22 : (0 : Int) * 250241384479121809 ≤ (17789353185000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17789353185000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G000082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G000082P04LogValue.lo = N3.frac (554241251651) (549755813888) := rfl
  have hBridge25 : q11EdgeS001G000082P04LogValue.hi = N3.frac (554241252423) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (554241251651 : Int) * (1099511627776 : Int) = (554241251651 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G000082P04LogValue.lo) = N3.frac (554241251651) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (554241252423 : Int) * (1099511627776 : Int) = (554241252423 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G000082P04LogValue.hi) = N3.frac (554241252423) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G000082P04AtanValue.lo = N3.frac (839939547323) (549755813888) := rfl
  have hBridge37 : q11EdgeS001G000082P04AtanValue.hi = N3.frac (209984886831) (137438953472) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((554241251651 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-545270376125 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G000082P04LogValue.lo) - (1 : Rat)) = N3.frac (-545270376125) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1251206922395609045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (11005732479422363284022870671360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (2069413528459472737691 : Int) * (-545270376125 : Int) * (11005732479422363284022870671360 : Int) = (-9027119144170080731999640272219 : Int) * 1251206922395609045000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS001G000082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G000082P04LogValue.lo) - (1 : Rat))) = N3.frac (-9027119144170080731999640272219) (11005732479422363284022870671360) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (250241384479121809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2149557124887180328910716928 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (17789353185000000 : Int) * (839939547323 : Int) * (2149557124887180328910716928 : Int) = (233468457209029191777421875 : Int) * 250241384479121809 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS001G000082Y * q11EdgeS001G000082P04AtanValue.lo) = N3.frac (233468457209029191777421875) (2149557124887180328910716928) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (11005732479422363284022870671360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2149557124887180328910716928 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (11005732479422363284022870671360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-9027119144170080731999640272219 : Int) * 2149557124887180328910716928 + (233468457209029191777421875 : Int) * 11005732479422363284022870671360) * (11005732479422363284022870671360 : Int) = (-7831760643259851270099240272219 : Int) * 11005732479422363284022870671360 * 2149557124887180328910716928 := rfl
  have hBridge57 : ((q11EdgeS001G000082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G000082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS001G000082Y * q11EdgeS001G000082P04AtanValue.lo)) = N3.frac (-7831760643259851270099240272219) (11005732479422363284022870671360) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((554241252423 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-545270375353 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G000082P04LogValue.hi) - (1 : Rat)) = N3.frac (-545270375353) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1251206922395609045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (1375716559927795410502858833920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (2069413528459472737691 : Int) * (-545270375353 : Int) * (1375716559927795410502858833920000 : Int) = (-1128389891423672847529242080529923 : Int) * 1251206922395609045000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS001G000082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G000082P04LogValue.hi) - (1 : Rat))) = N3.frac (-1128389891423672847529242080529923) (1375716559927795410502858833920000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (250241384479121809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (537389281221795082227679232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (17789353185000000 : Int) * (209984886831 : Int) * (537389281221795082227679232 : Int) = (58367114302326787605234375 : Int) * 250241384479121809 * 137438953472 := rfl
  have hBridge72 : (q11EdgeS001G000082Y * q11EdgeS001G000082P04AtanValue.hi) = N3.frac (58367114302326787605234375) (537389281221795082227679232) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1375716559927795410502858833920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (537389281221795082227679232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1375716559927795410502858833920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-1128389891423672847529242080529923 : Int) * 537389281221795082227679232 + (58367114302326787605234375 : Int) * 1375716559927795410502858833920000) * (1375716559927795410502858833920000 : Int) = (-978970078809716271259842080529923 : Int) * 1375716559927795410502858833920000 * 537389281221795082227679232 := rfl
  have hBridge77 : ((q11EdgeS001G000082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G000082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS001G000082Y * q11EdgeS001G000082P04AtanValue.hi)) = N3.frac (-978970078809716271259842080529923) (1375716559927795410502858833920000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (11005732479422363284022870671360 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-782420607563 : Int) * 11005732479422363284022870671360 ≤ (-7831760643259851270099240272219 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2835963040001692704418861940736 rfl
  have hInt80 : (-7831760643259851270099240272219 : Int) * 1099511627776 < ((-782420607563 : Int)+1) * 11005732479422363284022870671360 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8169769439420670579604008730623 rfl
  have hBridge81 : (rdn ((q11EdgeS001G000082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G000082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS001G000082Y * q11EdgeS001G000082P04AtanValue.lo))) = N3.frac (-782420607563) 1099511627776 := root129_rdn_cert (-782420607563 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1375716559927795410502858833920000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-782420606285 : Int)-1) * 1375716559927795410502858833920000 < (-978970078809716271259842080529923 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 325795491392928747799267615178751 rfl
  have hInt84 : (-978970078809716271259842080529923 : Int) * 1099511627776 ≤ (-782420606285 : Int) * 1375716559927795410502858833920000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1049921068534866662703591218741248 rfl
  have hBridge85 : (rup ((q11EdgeS001G000082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G000082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS001G000082Y * q11EdgeS001G000082P04AtanValue.hi))) = N3.frac (-782420606285) 1099511627776 := root129_rup_cert (-782420606285 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G000082P04.g.lo = N3.frac (-782420607563) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-782420607563 : Int) * 1099511627776 = (-782420607563 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G000082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G000082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS001G000082Y * q11EdgeS001G000082P04AtanValue.lo))) = q11EdgeS001G000082P04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G000082P04.g.hi = N3.frac (-782420606285) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-782420606285 : Int) * 1099511627776 = (-782420606285 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G000082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G000082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS001G000082Y * q11EdgeS001G000082P04AtanValue.hi))) = q11EdgeS001G000082P04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G000082P04.l.lo = N3.frac (554241251651) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (554241251651 : Int) * 1099511627776 = (554241251651 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G000082P04LogValue.lo) = q11EdgeS001G000082P04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G000082P04.l.hi = N3.frac (554241252423) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (554241252423 : Int) * 1099511627776 = (554241252423 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G000082P04LogValue.hi) = q11EdgeS001G000082P04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G000082P04.a.lo = N3.frac (839939547323) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (839939547323 : Int) * 549755813888 = (839939547323 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS001G000082P04AtanValue.lo = q11EdgeS001G000082P04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G000082P04.a.hi = N3.frac (209984886831) (137438953472) := rfl
  have hInt112 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (209984886831 : Int) * 137438953472 = (209984886831 : Int) * 137438953472 := rfl
  have hBridge115 : q11EdgeS001G000082P04AtanValue.hi = q11EdgeS001G000082P04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G000082P04_exact : edge (q11EdgeS001G000082X - pinnedEdge 4) q11EdgeS001G000082Y = q11EdgeS001G000082P04 := by
  rw [q11EdgeS001G000082P04U_exact]
  exact q11EdgeS001G000082P04AtU_exact

end Li2Lean.P0.Q11Data
end
