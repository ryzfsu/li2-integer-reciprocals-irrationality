/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G029.Coordinates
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
def q11EdgeS004G029082P07U : Rat := ((37815294089747475787 : Rat) / 48660518671778955625)
def q11EdgeS004G029082P07LogArgument : Rat := ((3396128096651747451195186072388151269369 : Rat) / 2367846077406548375709992720615719140625)
def q11EdgeS004G029082P07AtanArgument : Rat := ((37815294089747475787 : Rat) / 44341082864062500000)
theorem q11EdgeS004G029082P07U_exact : q11EdgeS004G029082X - pinnedEdge 7 = q11EdgeS004G029082P07U := by
  have hBridge1 : q11EdgeS004G029082X = N3.frac (740467020763990406921) (389284149374231645000) := rfl
  have hBridge2 : pinnedEdge 7 = N3.frac (36) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (389284149374231645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (48660518671778955625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((740467020763990406921 : Int) * 32 - (36 : Int) * 389284149374231645000) * (48660518671778955625 : Int) = (37815294089747475787 : Int) * 389284149374231645000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G029082X - pinnedEdge 7) = N3.frac (37815294089747475787) (48660518671778955625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G029082P07U = N3.frac (37815294089747475787) (48660518671778955625) := rfl
  have hInt9 : (48660518671778955625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (48660518671778955625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (37815294089747475787 : Int) * 48660518671778955625 = (37815294089747475787 : Int) * 48660518671778955625 := rfl
  have hBridge12 : (q11EdgeS004G029082X - pinnedEdge 7) = q11EdgeS004G029082P07U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G029082P07LogArgument_exact : q11EdgeS004G029082P07U ^ 2 + q11EdgeS004G029082Y ^ 2 = q11EdgeS004G029082P07LogArgument := by
  have hBridge1 : q11EdgeS004G029082P07U = N3.frac (37815294089747475787) (48660518671778955625) := rfl
  have hInt2 : (48660518671778955625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (48660518671778955625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2367846077406548375709992720615719140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (37815294089747475787 : Int) * (37815294089747475787 : Int) * (2367846077406548375709992720615719140625 : Int) = (1429996467094090373341182166138151269369 : Int) * 48660518671778955625 * 48660518671778955625 := rfl
  have hBridge6 : (q11EdgeS004G029082P07U * q11EdgeS004G029082P07U) = N3.frac (1429996467094090373341182166138151269369) (2367846077406548375709992720615719140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G029082P07U ^ 2) = (q11EdgeS004G029082P07U * q11EdgeS004G029082P07U) := pow_two q11EdgeS004G029082P07U
  have hBridge8 : (q11EdgeS004G029082P07U ^ 2) = N3.frac (1429996467094090373341182166138151269369) (2367846077406548375709992720615719140625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G029082Y = N3.frac (70945732582500000) (77856829874846329) := rfl
  have hInt10 : (77856829874846329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (77856829874846329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6061685958160763841817581364776241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (70945732582500000 : Int) * (70945732582500000 : Int) * (6061685958160763841817581364776241 : Int) = (5033296971667602119306250000000000 : Int) * 77856829874846329 * 77856829874846329 := rfl
  have hBridge14 : (q11EdgeS004G029082Y * q11EdgeS004G029082Y) = N3.frac (5033296971667602119306250000000000) (6061685958160763841817581364776241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G029082Y ^ 2) = (q11EdgeS004G029082Y * q11EdgeS004G029082Y) := pow_two q11EdgeS004G029082Y
  have hBridge16 : (q11EdgeS004G029082Y ^ 2) = N3.frac (5033296971667602119306250000000000) (6061685958160763841817581364776241) := hBridge15.trans hBridge14
  have hInt17 : (2367846077406548375709992720615719140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6061685958160763841817581364776241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2367846077406548375709992720615719140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((1429996467094090373341182166138151269369 : Int) * 6061685958160763841817581364776241 + (5033296971667602119306250000000000 : Int) * 2367846077406548375709992720615719140625) * (2367846077406548375709992720615719140625 : Int) = (3396128096651747451195186072388151269369 : Int) * 2367846077406548375709992720615719140625 * 6061685958160763841817581364776241 := rfl
  have hBridge21 : ((q11EdgeS004G029082P07U ^ 2) + (q11EdgeS004G029082Y ^ 2)) = N3.frac (3396128096651747451195186072388151269369) (2367846077406548375709992720615719140625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G029082P07LogArgument = N3.frac (3396128096651747451195186072388151269369) (2367846077406548375709992720615719140625) := rfl
  have hInt23 : (2367846077406548375709992720615719140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2367846077406548375709992720615719140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3396128096651747451195186072388151269369 : Int) * 2367846077406548375709992720615719140625 = (3396128096651747451195186072388151269369 : Int) * 2367846077406548375709992720615719140625 := rfl
  have hBridge26 : ((q11EdgeS004G029082P07U ^ 2) + (q11EdgeS004G029082Y ^ 2)) = q11EdgeS004G029082P07LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G029082P07AtanArgument_exact : q11EdgeS004G029082P07U / q11EdgeS004G029082Y = q11EdgeS004G029082P07AtanArgument := by
  have hBridge1 : q11EdgeS004G029082P07U = N3.frac (37815294089747475787) (48660518671778955625) := rfl
  have hBridge2 : q11EdgeS004G029082Y = N3.frac (70945732582500000) (77856829874846329) := rfl
  have hInt3 : (48660518671778955625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (77856829874846329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (44341082864062500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (70945732582500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (37815294089747475787 : Int) * 77856829874846329 * (44341082864062500000 : Int) = (37815294089747475787 : Int) * 48660518671778955625 * (70945732582500000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G029082P07U / q11EdgeS004G029082Y) = N3.frac (37815294089747475787) (44341082864062500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G029082P07AtanArgument = N3.frac (37815294089747475787) (44341082864062500000) := rfl
  have hInt10 : (44341082864062500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (44341082864062500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (37815294089747475787 : Int) * 44341082864062500000 = (37815294089747475787 : Int) * 44341082864062500000 := rfl
  have hBridge13 : (q11EdgeS004G029082P07U / q11EdgeS004G029082Y) = q11EdgeS004G029082P07AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G029082P07LogK : Int := 1
def q11EdgeS004G029082P07LogDown : Rat := ((788497691491 : Rat) / 1099511627776)
def q11EdgeS004G029082P07LogUp : Rat := ((197124422873 : Rat) / 274877906944)
def q11EdgeS004G029082P07LogY : Rat := ((-311013936285 : Rat) / 1888009319267)
theorem q11EdgeS004G029082P07LogK_exact : logRed q11EdgeS004G029082P07LogArgument = q11EdgeS004G029082P07LogK := by
  have hBridge1 : q11EdgeS004G029082P07LogArgument = N3.frac (3396128096651747451195186072388151269369) (2367846077406548375709992720615719140625) := rfl
  have hInt2 : (2367846077406548375709992720615719140625 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-974774855334938323206560974210871291771 : Int) * 3396128096651747451195186072388151269369 + (1398089303903783954333039640141592121700 : Int) * 2367846077406548375709992720615719140625 = 1 := rfl
  have hBridge4 : q11EdgeS004G029082P07LogArgument.num = (3396128096651747451195186072388151269369 : Int) ∧ q11EdgeS004G029082P07LogArgument.den = (2367846077406548375709992720615719140625 : Nat) := N3.canonical hInt2 (-974774855334938323206560974210871291771) (1398089303903783954333039640141592121700) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 131 ≤ 3396128096651747451195186072388151269369 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (3396128096651747451195186072388151269369 : Nat) < 2 ^ (131 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 3396128096651747451195186072388151269369 = 131 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 130 ≤ 2367846077406548375709992720615719140625 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (2367846077406548375709992720615719140625 : Nat) < 2 ^ (130 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 2367846077406548375709992720615719140625 = 130 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (2367846077406548375709992720615719140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4735692154813096751419985441231438281250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3396128096651747451195186072388151269369 : Int) * 1 * (4735692154813096751419985441231438281250 : Int) = (3396128096651747451195186072388151269369 : Int) * 2367846077406548375709992720615719140625 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS004G029082P07LogArgument / pow2z (1 : Int)) = N3.frac (3396128096651747451195186072388151269369) (4735692154813096751419985441231438281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (4735692154813096751419985441231438281250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4735692154813096751419985441231438281249 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (3396128096651747451195186072388151269369 : Int) * 3 ≤ (4 : Int) * 4735692154813096751419985441231438281250 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8754384329297144652094383547761299316893 rfl
  have hBridge42 : (q11EdgeS004G029082P07LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (4735692154813096751419985441231438281250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4735692154813096751419985441231438281249 rfl
  have hInt45 : (2 : Int) * 4735692154813096751419985441231438281250 ≤ (3396128096651747451195186072388151269369 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 716999980329048850745587334701577245607 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G029082P07LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (131 : Int) - 130 = 1 := rfl
  have he : (Nat.log2 q11EdgeS004G029082P07LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G029082P07LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 3396128096651747451195186072388151269369 : Int) - (Nat.log2 2367846077406548375709992720615719140625 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G029082P07LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS004G029082P07LogDown_exact : rdn (q11EdgeS004G029082P07LogArgument / pow2z q11EdgeS004G029082P07LogK) = q11EdgeS004G029082P07LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G029082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G029082P07LogK]
  have hBridge8 : pow2z q11EdgeS004G029082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G029082P07LogArgument = N3.frac (3396128096651747451195186072388151269369) (2367846077406548375709992720615719140625) := rfl
  have hInt10 : (2367846077406548375709992720615719140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4735692154813096751419985441231438281250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3396128096651747451195186072388151269369 : Int) * 1 * (4735692154813096751419985441231438281250 : Int) = (3396128096651747451195186072388151269369 : Int) * 2367846077406548375709992720615719140625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G029082P07LogArgument / pow2z q11EdgeS004G029082P07LogK) = N3.frac (3396128096651747451195186072388151269369) (4735692154813096751419985441231438281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (4735692154813096751419985441231438281250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (788497691491 : Int) * 4735692154813096751419985441231438281250 ≤ (3396128096651747451195186072388151269369 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3205322390988158534882236859960048549594 rfl
  have hInt18 : (3396128096651747451195186072388151269369 : Int) * 1099511627776 < ((788497691491 : Int)+1) * 4735692154813096751419985441231438281250 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1530369763824938216537748581271389731655 rfl
  have hBridge19 : (rdn (q11EdgeS004G029082P07LogArgument / pow2z q11EdgeS004G029082P07LogK)) = N3.frac (788497691491) 1099511627776 := root129_rdn_cert (788497691491 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G029082P07LogDown = N3.frac (788497691491) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (788497691491 : Int) * 1099511627776 = (788497691491 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G029082P07LogArgument / pow2z q11EdgeS004G029082P07LogK)) = q11EdgeS004G029082P07LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G029082P07LogUp_exact : rup (q11EdgeS004G029082P07LogArgument / pow2z q11EdgeS004G029082P07LogK) = q11EdgeS004G029082P07LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G029082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G029082P07LogK]
  have hBridge8 : pow2z q11EdgeS004G029082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G029082P07LogArgument = N3.frac (3396128096651747451195186072388151269369) (2367846077406548375709992720615719140625) := rfl
  have hInt10 : (2367846077406548375709992720615719140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4735692154813096751419985441231438281250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3396128096651747451195186072388151269369 : Int) * 1 * (4735692154813096751419985441231438281250 : Int) = (3396128096651747451195186072388151269369 : Int) * 2367846077406548375709992720615719140625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G029082P07LogArgument / pow2z q11EdgeS004G029082P07LogK) = N3.frac (3396128096651747451195186072388151269369) (4735692154813096751419985441231438281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (4735692154813096751419985441231438281250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((788497691492 : Int)-1) * 4735692154813096751419985441231438281250 < (3396128096651747451195186072388151269369 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3205322390988158534882236859960048549593 rfl
  have hInt18 : (3396128096651747451195186072388151269369 : Int) * 1099511627776 ≤ (788497691492 : Int) * 4735692154813096751419985441231438281250 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1530369763824938216537748581271389731656 rfl
  have hBridge19 : (rup (q11EdgeS004G029082P07LogArgument / pow2z q11EdgeS004G029082P07LogK)) = N3.frac (788497691492) 1099511627776 := root129_rup_cert (788497691492 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G029082P07LogUp = N3.frac (197124422873) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (788497691492 : Int) * 274877906944 = (197124422873 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G029082P07LogArgument / pow2z q11EdgeS004G029082P07LogK)) = q11EdgeS004G029082P07LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G029082P07LogY_exact : logCoordinate q11EdgeS004G029082P07LogDown = q11EdgeS004G029082P07LogY := by
  have hBridge1 : q11EdgeS004G029082P07LogDown = N3.frac (788497691491) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((788497691491 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-311013936285 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G029082P07LogDown - (1 : Rat)) = N3.frac (-311013936285) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((788497691491 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1888009319267 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G029082P07LogDown + (1 : Rat)) = N3.frac (1888009319267) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1888009319267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1888009319267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-311013936285 : Int) * 1099511627776 * (1888009319267 : Int) = (-311013936285 : Int) * 1099511627776 * (1888009319267 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G029082P07LogDown - (1 : Rat)) / (q11EdgeS004G029082P07LogDown + (1 : Rat))) = N3.frac (-311013936285) (1888009319267) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G029082P07LogDown = ((q11EdgeS004G029082P07LogDown - (1 : Rat)) / (q11EdgeS004G029082P07LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G029082P07LogDown = N3.frac (-311013936285) (1888009319267) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G029082P07LogY = N3.frac (-311013936285) (1888009319267) := rfl
  have hInt23 : (1888009319267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1888009319267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-311013936285 : Int) * 1888009319267 = (-311013936285 : Int) * 1888009319267 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G029082P07LogDown = q11EdgeS004G029082P07LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G029082P07LogH0 : Rat := ((44720580099289382138554936216014051490509390014475144204545690123190761222613594545677690959203782044058617279272755181156348 : Rat) / 44313092737484014226034134015809184075596052271838403607735888030891731803269691788442787170500498811510587659565054010679573)
def q11EdgeS004G029082P07LogH1 : Rat := ((12637922816966146404564603238339583837547765118721855497202091183883417594675894553852884186890682637 : Rat) / 37294522337688294129184099256398750652197909030168006769958486830881331599719629022703835576242220871)
def q11EdgeS004G029082P07LogH2 : Rat := ((3556567737273636743844028689631053254556820312283130964926674886866744974688 : Rat) / 17437552631780565479461702318647204768922071165573095496714411541328119799065)
def q11EdgeS004G029082P07LogH3 : Rat := ((142783929570061250106692292891500369634827817107431 : Rat) / 978379309538994466830660550576657737222114940433117)
def q11EdgeS004G029082P07LogH4 : Rat := ((40080938103100858468001204 : Rat) / 352893339774265033004311611)
def q11EdgeS004G029082P07LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G029082P07LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G029082P07LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G029082P07LogP1 : Rat := ((96729668563490039601225 : Rat) / 3564579189639040737417289)
def q11EdgeS004G029082P07LogP2 : Rat := ((9356628780402633221387718016390118757021500625 : Rat) / 12706224799207720348450137020476074509378116109521)
def q11EdgeS004G029082P07LogP3 : Rat := ((905063600799958739833645831123068763552763846330868560710026088265625 : Rat) / 45292344498131338907692733295187544854343041988501546744712757250202908569)
def q11EdgeS004G029082P07LogP4 : Rat := ((87546502134258867574202981372325644887838493528983629722900243477915520643199908526875390625 : Rat) / 161448148648001273286511252192202383775748523940121241428391717882603167098353372392657296866849441)
def q11EdgeS004G029082P07LogP5 : Rat := ((8468344135339733641090878023908505042594753350803484072570003963619733814494684860386806051839873915492141103515625 : Rat) / 575494710876415769169274467737781611371377302231667579321245299102490023419086906343412820396110374175462177396948753385449)
def q11EdgeS004G029082P07LogP6 : Rat := ((819140121492987074490539779518707973747825928972913718656650894884796005345583475636345300866499595430158908465397528517785103320556640625 : Rat) / 2051396470137408166110437847382411934440609338845609192765264996444221203763423604452180942699041636235170909862495337505940110279324922387373627761)
theorem q11EdgeS004G029082P07LogH6_exact : hsum (q11EdgeS004G029082P07LogY ^ 2) 6 0 = q11EdgeS004G029082P07LogH6 := by
  have hBridge1 : q11EdgeS004G029082P07LogY = N3.frac (-311013936285) (1888009319267) := rfl
  have hInt2 : (1888009319267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1888009319267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3564579189639040737417289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-311013936285 : Int) * (-311013936285 : Int) * (3564579189639040737417289 : Int) = (96729668563490039601225 : Int) * 1888009319267 * 1888009319267 := rfl
  have hBridge6 : (q11EdgeS004G029082P07LogY * q11EdgeS004G029082P07LogY) = N3.frac (96729668563490039601225) (3564579189639040737417289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G029082P07LogY ^ 2) = (q11EdgeS004G029082P07LogY * q11EdgeS004G029082P07LogY) := pow_two q11EdgeS004G029082P07LogY
  have hBridge8 : (q11EdgeS004G029082P07LogY ^ 2) = N3.frac (96729668563490039601225) (3564579189639040737417289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G029082P07LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G029082P07LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G029082P07LogH5_exact : hsum (q11EdgeS004G029082P07LogY ^ 2) 5 1 = q11EdgeS004G029082P07LogH5 := by
  have hBridge1 : q11EdgeS004G029082P07LogY = N3.frac (-311013936285) (1888009319267) := rfl
  have hInt2 : (1888009319267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1888009319267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3564579189639040737417289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-311013936285 : Int) * (-311013936285 : Int) * (3564579189639040737417289 : Int) = (96729668563490039601225 : Int) * 1888009319267 * 1888009319267 := rfl
  have hBridge6 : (q11EdgeS004G029082P07LogY * q11EdgeS004G029082P07LogY) = N3.frac (96729668563490039601225) (3564579189639040737417289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G029082P07LogY ^ 2) = (q11EdgeS004G029082P07LogY * q11EdgeS004G029082P07LogY) := pow_two q11EdgeS004G029082P07LogY
  have hBridge8 : (q11EdgeS004G029082P07LogY ^ 2) = N3.frac (96729668563490039601225) (3564579189639040737417289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G029082P07LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G029082P07LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3564579189639040737417289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (96729668563490039601225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3564579189639040737417289 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G029082P07LogY ^ 2) * q11EdgeS004G029082P07LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G029082P07LogY ^ 2) * q11EdgeS004G029082P07LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G029082P07LogY ^ 2) * q11EdgeS004G029082P07LogH6)) = q11EdgeS004G029082P07LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G029082P07LogY ^ 2) 5 0 q11EdgeS004G029082P07LogH6 q11EdgeS004G029082P07LogH5 q11EdgeS004G029082P07LogH6_exact hBridge32
theorem q11EdgeS004G029082P07LogH4_exact : hsum (q11EdgeS004G029082P07LogY ^ 2) 4 2 = q11EdgeS004G029082P07LogH4 := by
  have hBridge1 : q11EdgeS004G029082P07LogY = N3.frac (-311013936285) (1888009319267) := rfl
  have hInt2 : (1888009319267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1888009319267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3564579189639040737417289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-311013936285 : Int) * (-311013936285 : Int) * (3564579189639040737417289 : Int) = (96729668563490039601225 : Int) * 1888009319267 * 1888009319267 := rfl
  have hBridge6 : (q11EdgeS004G029082P07LogY * q11EdgeS004G029082P07LogY) = N3.frac (96729668563490039601225) (3564579189639040737417289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G029082P07LogY ^ 2) = (q11EdgeS004G029082P07LogY * q11EdgeS004G029082P07LogY) := pow_two q11EdgeS004G029082P07LogY
  have hBridge8 : (q11EdgeS004G029082P07LogY ^ 2) = N3.frac (96729668563490039601225) (3564579189639040737417289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G029082P07LogH4 = N3.frac (40080938103100858468001204) (352893339774265033004311611) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G029082P07LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3564579189639040737417289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (39210371086029448111590179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (96729668563490039601225 : Int) * (1 : Int) * (39210371086029448111590179 : Int) = (96729668563490039601225 : Int) * 3564579189639040737417289 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G029082P07LogY ^ 2) * q11EdgeS004G029082P07LogH5) = N3.frac (96729668563490039601225) (39210371086029448111590179) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (39210371086029448111590179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (352893339774265033004311611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 39210371086029448111590179 + (96729668563490039601225 : Int) * 9) * (352893339774265033004311611 : Int) = (40080938103100858468001204 : Int) * 9 * 39210371086029448111590179 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G029082P07LogY ^ 2) * q11EdgeS004G029082P07LogH5)) = N3.frac (40080938103100858468001204) (352893339774265033004311611) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (352893339774265033004311611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (352893339774265033004311611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (40080938103100858468001204 : Int) * 352893339774265033004311611 = (40080938103100858468001204 : Int) * 352893339774265033004311611 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G029082P07LogY ^ 2) * q11EdgeS004G029082P07LogH5)) = q11EdgeS004G029082P07LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G029082P07LogY ^ 2) 4 1 q11EdgeS004G029082P07LogH5 q11EdgeS004G029082P07LogH4 q11EdgeS004G029082P07LogH5_exact hBridge32
theorem q11EdgeS004G029082P07LogH3_exact : hsum (q11EdgeS004G029082P07LogY ^ 2) 3 3 = q11EdgeS004G029082P07LogH3 := by
  have hBridge1 : q11EdgeS004G029082P07LogY = N3.frac (-311013936285) (1888009319267) := rfl
  have hInt2 : (1888009319267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1888009319267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3564579189639040737417289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-311013936285 : Int) * (-311013936285 : Int) * (3564579189639040737417289 : Int) = (96729668563490039601225 : Int) * 1888009319267 * 1888009319267 := rfl
  have hBridge6 : (q11EdgeS004G029082P07LogY * q11EdgeS004G029082P07LogY) = N3.frac (96729668563490039601225) (3564579189639040737417289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G029082P07LogY ^ 2) = (q11EdgeS004G029082P07LogY * q11EdgeS004G029082P07LogY) := pow_two q11EdgeS004G029082P07LogY
  have hBridge8 : (q11EdgeS004G029082P07LogY ^ 2) = N3.frac (96729668563490039601225) (3564579189639040737417289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G029082P07LogH3 = N3.frac (142783929570061250106692292891500369634827817107431) (978379309538994466830660550576657737222114940433117) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G029082P07LogH4 = N3.frac (40080938103100858468001204) (352893339774265033004311611) := rfl
  have hInt19 : (3564579189639040737417289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (352893339774265033004311611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (139768472791284923832951507225236819603159277204731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (96729668563490039601225 : Int) * (40080938103100858468001204 : Int) * (139768472791284923832951507225236819603159277204731 : Int) = (430779539825189467677255095180507147381219986100 : Int) * 3564579189639040737417289 * 352893339774265033004311611 := rfl
  have hBridge23 : ((q11EdgeS004G029082P07LogY ^ 2) * q11EdgeS004G029082P07LogH4) = N3.frac (430779539825189467677255095180507147381219986100) (139768472791284923832951507225236819603159277204731) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (139768472791284923832951507225236819603159277204731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (978379309538994466830660550576657737222114940433117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 139768472791284923832951507225236819603159277204731 + (430779539825189467677255095180507147381219986100 : Int) * 7) * (978379309538994466830660550576657737222114940433117 : Int) = (142783929570061250106692292891500369634827817107431 : Int) * 7 * 139768472791284923832951507225236819603159277204731 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G029082P07LogY ^ 2) * q11EdgeS004G029082P07LogH4)) = N3.frac (142783929570061250106692292891500369634827817107431) (978379309538994466830660550576657737222114940433117) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (978379309538994466830660550576657737222114940433117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (978379309538994466830660550576657737222114940433117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (142783929570061250106692292891500369634827817107431 : Int) * 978379309538994466830660550576657737222114940433117 = (142783929570061250106692292891500369634827817107431 : Int) * 978379309538994466830660550576657737222114940433117 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G029082P07LogY ^ 2) * q11EdgeS004G029082P07LogH4)) = q11EdgeS004G029082P07LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G029082P07LogY ^ 2) 3 2 q11EdgeS004G029082P07LogH4 q11EdgeS004G029082P07LogH3 q11EdgeS004G029082P07LogH4_exact hBridge32
theorem q11EdgeS004G029082P07LogH2_exact : hsum (q11EdgeS004G029082P07LogY ^ 2) 2 4 = q11EdgeS004G029082P07LogH2 := by
  have hBridge1 : q11EdgeS004G029082P07LogY = N3.frac (-311013936285) (1888009319267) := rfl
  have hInt2 : (1888009319267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1888009319267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3564579189639040737417289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-311013936285 : Int) * (-311013936285 : Int) * (3564579189639040737417289 : Int) = (96729668563490039601225 : Int) * 1888009319267 * 1888009319267 := rfl
  have hBridge6 : (q11EdgeS004G029082P07LogY * q11EdgeS004G029082P07LogY) = N3.frac (96729668563490039601225) (3564579189639040737417289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G029082P07LogY ^ 2) = (q11EdgeS004G029082P07LogY * q11EdgeS004G029082P07LogY) := pow_two q11EdgeS004G029082P07LogY
  have hBridge8 : (q11EdgeS004G029082P07LogY ^ 2) = N3.frac (96729668563490039601225) (3564579189639040737417289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G029082P07LogH2 = N3.frac (3556567737273636743844028689631053254556820312283130964926674886866744974688) (17437552631780565479461702318647204768922071165573095496714411541328119799065) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G029082P07LogH3 = N3.frac (142783929570061250106692292891500369634827817107431) (978379309538994466830660550576657737222114940433117) := rfl
  have hInt19 : (3564579189639040737417289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (978379309538994466830660550576657737222114940433117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3487510526356113095892340463729440953784414233114619099342882308265623959813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (96729668563490039601225 : Int) * (142783929570061250106692292891500369634827817107431 : Int) * (3487510526356113095892340463729440953784414233114619099342882308265623959813 : Int) = (13811442183504729590337645180322460154481215833702373116758515720224202975 : Int) * 3564579189639040737417289 * 978379309538994466830660550576657737222114940433117 := rfl
  have hBridge23 : ((q11EdgeS004G029082P07LogY ^ 2) * q11EdgeS004G029082P07LogH3) = N3.frac (13811442183504729590337645180322460154481215833702373116758515720224202975) (3487510526356113095892340463729440953784414233114619099342882308265623959813) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3487510526356113095892340463729440953784414233114619099342882308265623959813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (17437552631780565479461702318647204768922071165573095496714411541328119799065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3487510526356113095892340463729440953784414233114619099342882308265623959813 + (13811442183504729590337645180322460154481215833702373116758515720224202975 : Int) * 5) * (17437552631780565479461702318647204768922071165573095496714411541328119799065 : Int) = (3556567737273636743844028689631053254556820312283130964926674886866744974688 : Int) * 5 * 3487510526356113095892340463729440953784414233114619099342882308265623959813 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G029082P07LogY ^ 2) * q11EdgeS004G029082P07LogH3)) = N3.frac (3556567737273636743844028689631053254556820312283130964926674886866744974688) (17437552631780565479461702318647204768922071165573095496714411541328119799065) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (17437552631780565479461702318647204768922071165573095496714411541328119799065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (17437552631780565479461702318647204768922071165573095496714411541328119799065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3556567737273636743844028689631053254556820312283130964926674886866744974688 : Int) * 17437552631780565479461702318647204768922071165573095496714411541328119799065 = (3556567737273636743844028689631053254556820312283130964926674886866744974688 : Int) * 17437552631780565479461702318647204768922071165573095496714411541328119799065 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G029082P07LogY ^ 2) * q11EdgeS004G029082P07LogH3)) = q11EdgeS004G029082P07LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G029082P07LogY ^ 2) 2 3 q11EdgeS004G029082P07LogH3 q11EdgeS004G029082P07LogH2 q11EdgeS004G029082P07LogH3_exact hBridge32
theorem q11EdgeS004G029082P07LogH1_exact : hsum (q11EdgeS004G029082P07LogY ^ 2) 1 5 = q11EdgeS004G029082P07LogH1 := by
  have hBridge1 : q11EdgeS004G029082P07LogY = N3.frac (-311013936285) (1888009319267) := rfl
  have hInt2 : (1888009319267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1888009319267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3564579189639040737417289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-311013936285 : Int) * (-311013936285 : Int) * (3564579189639040737417289 : Int) = (96729668563490039601225 : Int) * 1888009319267 * 1888009319267 := rfl
  have hBridge6 : (q11EdgeS004G029082P07LogY * q11EdgeS004G029082P07LogY) = N3.frac (96729668563490039601225) (3564579189639040737417289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G029082P07LogY ^ 2) = (q11EdgeS004G029082P07LogY * q11EdgeS004G029082P07LogY) := pow_two q11EdgeS004G029082P07LogY
  have hBridge8 : (q11EdgeS004G029082P07LogY ^ 2) = N3.frac (96729668563490039601225) (3564579189639040737417289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G029082P07LogH1 = N3.frac (12637922816966146404564603238339583837547765118721855497202091183883417594675894553852884186890682637) (37294522337688294129184099256398750652197909030168006769958486830881331599719629022703835576242220871) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G029082P07LogH2 = N3.frac (3556567737273636743844028689631053254556820312283130964926674886866744974688) (17437552631780565479461702318647204768922071165573095496714411541328119799065) := rfl
  have hInt19 : (3564579189639040737417289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (17437552631780565479461702318647204768922071165573095496714411541328119799065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (12431507445896098043061366418799583550732636343389335589986162276960443866573209674234611858747406957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (96729668563490039601225 : Int) * (3556567737273636743844028689631053254556820312283130964926674886866744974688 : Int) * (12431507445896098043061366418799583550732636343389335589986162276960443866573209674234611858747406957 : Int) = (68805123690016120501078939846666762271709591777506635738642968974324576034228293206090776047758560 : Int) * 3564579189639040737417289 * 17437552631780565479461702318647204768922071165573095496714411541328119799065 := rfl
  have hBridge23 : ((q11EdgeS004G029082P07LogY ^ 2) * q11EdgeS004G029082P07LogH2) = N3.frac (68805123690016120501078939846666762271709591777506635738642968974324576034228293206090776047758560) (12431507445896098043061366418799583550732636343389335589986162276960443866573209674234611858747406957) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (12431507445896098043061366418799583550732636343389335589986162276960443866573209674234611858747406957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (37294522337688294129184099256398750652197909030168006769958486830881331599719629022703835576242220871 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 12431507445896098043061366418799583550732636343389335589986162276960443866573209674234611858747406957 + (68805123690016120501078939846666762271709591777506635738642968974324576034228293206090776047758560 : Int) * 3) * (37294522337688294129184099256398750652197909030168006769958486830881331599719629022703835576242220871 : Int) = (12637922816966146404564603238339583837547765118721855497202091183883417594675894553852884186890682637 : Int) * 3 * 12431507445896098043061366418799583550732636343389335589986162276960443866573209674234611858747406957 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G029082P07LogY ^ 2) * q11EdgeS004G029082P07LogH2)) = N3.frac (12637922816966146404564603238339583837547765118721855497202091183883417594675894553852884186890682637) (37294522337688294129184099256398750652197909030168006769958486830881331599719629022703835576242220871) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (37294522337688294129184099256398750652197909030168006769958486830881331599719629022703835576242220871 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (37294522337688294129184099256398750652197909030168006769958486830881331599719629022703835576242220871 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (12637922816966146404564603238339583837547765118721855497202091183883417594675894553852884186890682637 : Int) * 37294522337688294129184099256398750652197909030168006769958486830881331599719629022703835576242220871 = (12637922816966146404564603238339583837547765118721855497202091183883417594675894553852884186890682637 : Int) * 37294522337688294129184099256398750652197909030168006769958486830881331599719629022703835576242220871 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G029082P07LogY ^ 2) * q11EdgeS004G029082P07LogH2)) = q11EdgeS004G029082P07LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G029082P07LogY ^ 2) 1 4 q11EdgeS004G029082P07LogH2 q11EdgeS004G029082P07LogH1 q11EdgeS004G029082P07LogH2_exact hBridge32
theorem q11EdgeS004G029082P07LogH0_exact : hsum (q11EdgeS004G029082P07LogY ^ 2) 0 6 = q11EdgeS004G029082P07LogH0 := by
  have hBridge1 : q11EdgeS004G029082P07LogY = N3.frac (-311013936285) (1888009319267) := rfl
  have hInt2 : (1888009319267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1888009319267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3564579189639040737417289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-311013936285 : Int) * (-311013936285 : Int) * (3564579189639040737417289 : Int) = (96729668563490039601225 : Int) * 1888009319267 * 1888009319267 := rfl
  have hBridge6 : (q11EdgeS004G029082P07LogY * q11EdgeS004G029082P07LogY) = N3.frac (96729668563490039601225) (3564579189639040737417289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G029082P07LogY ^ 2) = (q11EdgeS004G029082P07LogY * q11EdgeS004G029082P07LogY) := pow_two q11EdgeS004G029082P07LogY
  have hBridge8 : (q11EdgeS004G029082P07LogY ^ 2) = N3.frac (96729668563490039601225) (3564579189639040737417289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G029082P07LogH0 = N3.frac (44720580099289382138554936216014051490509390014475144204545690123190761222613594545677690959203782044058617279272755181156348) (44313092737484014226034134015809184075596052271838403607735888030891731803269691788442787170500498811510587659565054010679573) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G029082P07LogH1 = N3.frac (12637922816966146404564603238339583837547765118721855497202091183883417594675894553852884186890682637) (37294522337688294129184099256398750652197909030168006769958486830881331599719629022703835576242220871) := rfl
  have hInt19 : (3564579189639040737417289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (37294522337688294129184099256398750652197909030168006769958486830881331599719629022703835576242220871 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (44313092737484014226034134015809184075596052271838403607735888030891731803269691788442787170500498811510587659565054010679573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (96729668563490039601225 : Int) * (12637922816966146404564603238339583837547765118721855497202091183883417594675894553852884186890682637 : Int) * (44313092737484014226034134015809184075596052271838403607735888030891731803269691788442787170500498811510587659565054010679573 : Int) = (407487361805367912520802200204867414913337742636740596809802092299029419343902757234903788703283232548029619707701170476775 : Int) * 3564579189639040737417289 * 37294522337688294129184099256398750652197909030168006769958486830881331599719629022703835576242220871 := rfl
  have hBridge23 : ((q11EdgeS004G029082P07LogY ^ 2) * q11EdgeS004G029082P07LogH1) = N3.frac (407487361805367912520802200204867414913337742636740596809802092299029419343902757234903788703283232548029619707701170476775) (44313092737484014226034134015809184075596052271838403607735888030891731803269691788442787170500498811510587659565054010679573) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (44313092737484014226034134015809184075596052271838403607735888030891731803269691788442787170500498811510587659565054010679573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (44313092737484014226034134015809184075596052271838403607735888030891731803269691788442787170500498811510587659565054010679573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 44313092737484014226034134015809184075596052271838403607735888030891731803269691788442787170500498811510587659565054010679573 + (407487361805367912520802200204867414913337742636740596809802092299029419343902757234903788703283232548029619707701170476775 : Int) * 1) * (44313092737484014226034134015809184075596052271838403607735888030891731803269691788442787170500498811510587659565054010679573 : Int) = (44720580099289382138554936216014051490509390014475144204545690123190761222613594545677690959203782044058617279272755181156348 : Int) * 1 * 44313092737484014226034134015809184075596052271838403607735888030891731803269691788442787170500498811510587659565054010679573 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G029082P07LogY ^ 2) * q11EdgeS004G029082P07LogH1)) = N3.frac (44720580099289382138554936216014051490509390014475144204545690123190761222613594545677690959203782044058617279272755181156348) (44313092737484014226034134015809184075596052271838403607735888030891731803269691788442787170500498811510587659565054010679573) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (44313092737484014226034134015809184075596052271838403607735888030891731803269691788442787170500498811510587659565054010679573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (44313092737484014226034134015809184075596052271838403607735888030891731803269691788442787170500498811510587659565054010679573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (44720580099289382138554936216014051490509390014475144204545690123190761222613594545677690959203782044058617279272755181156348 : Int) * 44313092737484014226034134015809184075596052271838403607735888030891731803269691788442787170500498811510587659565054010679573 = (44720580099289382138554936216014051490509390014475144204545690123190761222613594545677690959203782044058617279272755181156348 : Int) * 44313092737484014226034134015809184075596052271838403607735888030891731803269691788442787170500498811510587659565054010679573 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G029082P07LogY ^ 2) * q11EdgeS004G029082P07LogH1)) = q11EdgeS004G029082P07LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G029082P07LogY ^ 2) 0 5 q11EdgeS004G029082P07LogH1 q11EdgeS004G029082P07LogH0 q11EdgeS004G029082P07LogH1_exact hBridge32
theorem q11EdgeS004G029082P07LogP0_exact : (q11EdgeS004G029082P07LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G029082P07LogP0 := by
  have hBridge1 : q11EdgeS004G029082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G029082P07LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G029082P07LogP1_exact : (q11EdgeS004G029082P07LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G029082P07LogP1 := by
  have hBridge1 : q11EdgeS004G029082P07LogP1 = N3.frac (96729668563490039601225) (3564579189639040737417289) := rfl
  have hBridge2 : q11EdgeS004G029082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G029082P07LogY = N3.frac (-311013936285) (1888009319267) := rfl
  have hInt4 : (1888009319267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1888009319267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3564579189639040737417289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-311013936285 : Int) * (-311013936285 : Int) * (3564579189639040737417289 : Int) = (96729668563490039601225 : Int) * 1888009319267 * 1888009319267 := rfl
  have hBridge8 : (q11EdgeS004G029082P07LogY * q11EdgeS004G029082P07LogY) = N3.frac (96729668563490039601225) (3564579189639040737417289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G029082P07LogY ^ 2) = (q11EdgeS004G029082P07LogY * q11EdgeS004G029082P07LogY) := pow_two q11EdgeS004G029082P07LogY
  have hBridge10 : (q11EdgeS004G029082P07LogY ^ 2) = N3.frac (96729668563490039601225) (3564579189639040737417289) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3564579189639040737417289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3564579189639040737417289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (96729668563490039601225 : Int) * (3564579189639040737417289 : Int) = (96729668563490039601225 : Int) * 1 * 3564579189639040737417289 := rfl
  have hBridge15 : (q11EdgeS004G029082P07LogP0 * (q11EdgeS004G029082P07LogY ^ 2)) = N3.frac (96729668563490039601225) (3564579189639040737417289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3564579189639040737417289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3564579189639040737417289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (96729668563490039601225 : Int) * 3564579189639040737417289 = (96729668563490039601225 : Int) * 3564579189639040737417289 := rfl
  have hBridge19 : (q11EdgeS004G029082P07LogP0 * (q11EdgeS004G029082P07LogY ^ 2)) = q11EdgeS004G029082P07LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G029082P07LogY ^ 2) 0 q11EdgeS004G029082P07LogP0 q11EdgeS004G029082P07LogP1 q11EdgeS004G029082P07LogP0_exact hBridge19
theorem q11EdgeS004G029082P07LogP2_exact : (q11EdgeS004G029082P07LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G029082P07LogP2 := by
  have hBridge1 : q11EdgeS004G029082P07LogP2 = N3.frac (9356628780402633221387718016390118757021500625) (12706224799207720348450137020476074509378116109521) := rfl
  have hBridge2 : q11EdgeS004G029082P07LogP1 = N3.frac (96729668563490039601225) (3564579189639040737417289) := rfl
  have hBridge3 : q11EdgeS004G029082P07LogY = N3.frac (-311013936285) (1888009319267) := rfl
  have hInt4 : (1888009319267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1888009319267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3564579189639040737417289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-311013936285 : Int) * (-311013936285 : Int) * (3564579189639040737417289 : Int) = (96729668563490039601225 : Int) * 1888009319267 * 1888009319267 := rfl
  have hBridge8 : (q11EdgeS004G029082P07LogY * q11EdgeS004G029082P07LogY) = N3.frac (96729668563490039601225) (3564579189639040737417289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G029082P07LogY ^ 2) = (q11EdgeS004G029082P07LogY * q11EdgeS004G029082P07LogY) := pow_two q11EdgeS004G029082P07LogY
  have hBridge10 : (q11EdgeS004G029082P07LogY ^ 2) = N3.frac (96729668563490039601225) (3564579189639040737417289) := hBridge9.trans hBridge8
  have hInt11 : (3564579189639040737417289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3564579189639040737417289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (12706224799207720348450137020476074509378116109521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (96729668563490039601225 : Int) * (96729668563490039601225 : Int) * (12706224799207720348450137020476074509378116109521 : Int) = (9356628780402633221387718016390118757021500625 : Int) * 3564579189639040737417289 * 3564579189639040737417289 := rfl
  have hBridge15 : (q11EdgeS004G029082P07LogP1 * (q11EdgeS004G029082P07LogY ^ 2)) = N3.frac (9356628780402633221387718016390118757021500625) (12706224799207720348450137020476074509378116109521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (12706224799207720348450137020476074509378116109521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (12706224799207720348450137020476074509378116109521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9356628780402633221387718016390118757021500625 : Int) * 12706224799207720348450137020476074509378116109521 = (9356628780402633221387718016390118757021500625 : Int) * 12706224799207720348450137020476074509378116109521 := rfl
  have hBridge19 : (q11EdgeS004G029082P07LogP1 * (q11EdgeS004G029082P07LogY ^ 2)) = q11EdgeS004G029082P07LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G029082P07LogY ^ 2) 1 q11EdgeS004G029082P07LogP1 q11EdgeS004G029082P07LogP2 q11EdgeS004G029082P07LogP1_exact hBridge19
theorem q11EdgeS004G029082P07LogP3_exact : (q11EdgeS004G029082P07LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G029082P07LogP3 := by
  have hBridge1 : q11EdgeS004G029082P07LogP3 = N3.frac (905063600799958739833645831123068763552763846330868560710026088265625) (45292344498131338907692733295187544854343041988501546744712757250202908569) := rfl
  have hBridge2 : q11EdgeS004G029082P07LogP2 = N3.frac (9356628780402633221387718016390118757021500625) (12706224799207720348450137020476074509378116109521) := rfl
  have hBridge3 : q11EdgeS004G029082P07LogY = N3.frac (-311013936285) (1888009319267) := rfl
  have hInt4 : (1888009319267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1888009319267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3564579189639040737417289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-311013936285 : Int) * (-311013936285 : Int) * (3564579189639040737417289 : Int) = (96729668563490039601225 : Int) * 1888009319267 * 1888009319267 := rfl
  have hBridge8 : (q11EdgeS004G029082P07LogY * q11EdgeS004G029082P07LogY) = N3.frac (96729668563490039601225) (3564579189639040737417289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G029082P07LogY ^ 2) = (q11EdgeS004G029082P07LogY * q11EdgeS004G029082P07LogY) := pow_two q11EdgeS004G029082P07LogY
  have hBridge10 : (q11EdgeS004G029082P07LogY ^ 2) = N3.frac (96729668563490039601225) (3564579189639040737417289) := hBridge9.trans hBridge8
  have hInt11 : (12706224799207720348450137020476074509378116109521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3564579189639040737417289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (45292344498131338907692733295187544854343041988501546744712757250202908569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9356628780402633221387718016390118757021500625 : Int) * (96729668563490039601225 : Int) * (45292344498131338907692733295187544854343041988501546744712757250202908569 : Int) = (905063600799958739833645831123068763552763846330868560710026088265625 : Int) * 12706224799207720348450137020476074509378116109521 * 3564579189639040737417289 := rfl
  have hBridge15 : (q11EdgeS004G029082P07LogP2 * (q11EdgeS004G029082P07LogY ^ 2)) = N3.frac (905063600799958739833645831123068763552763846330868560710026088265625) (45292344498131338907692733295187544854343041988501546744712757250202908569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (45292344498131338907692733295187544854343041988501546744712757250202908569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (45292344498131338907692733295187544854343041988501546744712757250202908569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (905063600799958739833645831123068763552763846330868560710026088265625 : Int) * 45292344498131338907692733295187544854343041988501546744712757250202908569 = (905063600799958739833645831123068763552763846330868560710026088265625 : Int) * 45292344498131338907692733295187544854343041988501546744712757250202908569 := rfl
  have hBridge19 : (q11EdgeS004G029082P07LogP2 * (q11EdgeS004G029082P07LogY ^ 2)) = q11EdgeS004G029082P07LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G029082P07LogY ^ 2) 2 q11EdgeS004G029082P07LogP2 q11EdgeS004G029082P07LogP3 q11EdgeS004G029082P07LogP2_exact hBridge19
theorem q11EdgeS004G029082P07LogP4_exact : (q11EdgeS004G029082P07LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G029082P07LogP4 := by
  have hBridge1 : q11EdgeS004G029082P07LogP4 = N3.frac (87546502134258867574202981372325644887838493528983629722900243477915520643199908526875390625) (161448148648001273286511252192202383775748523940121241428391717882603167098353372392657296866849441) := rfl
  have hBridge2 : q11EdgeS004G029082P07LogP3 = N3.frac (905063600799958739833645831123068763552763846330868560710026088265625) (45292344498131338907692733295187544854343041988501546744712757250202908569) := rfl
  have hBridge3 : q11EdgeS004G029082P07LogY = N3.frac (-311013936285) (1888009319267) := rfl
  have hInt4 : (1888009319267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1888009319267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3564579189639040737417289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-311013936285 : Int) * (-311013936285 : Int) * (3564579189639040737417289 : Int) = (96729668563490039601225 : Int) * 1888009319267 * 1888009319267 := rfl
  have hBridge8 : (q11EdgeS004G029082P07LogY * q11EdgeS004G029082P07LogY) = N3.frac (96729668563490039601225) (3564579189639040737417289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G029082P07LogY ^ 2) = (q11EdgeS004G029082P07LogY * q11EdgeS004G029082P07LogY) := pow_two q11EdgeS004G029082P07LogY
  have hBridge10 : (q11EdgeS004G029082P07LogY ^ 2) = N3.frac (96729668563490039601225) (3564579189639040737417289) := hBridge9.trans hBridge8
  have hInt11 : (45292344498131338907692733295187544854343041988501546744712757250202908569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3564579189639040737417289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (161448148648001273286511252192202383775748523940121241428391717882603167098353372392657296866849441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (905063600799958739833645831123068763552763846330868560710026088265625 : Int) * (96729668563490039601225 : Int) * (161448148648001273286511252192202383775748523940121241428391717882603167098353372392657296866849441 : Int) = (87546502134258867574202981372325644887838493528983629722900243477915520643199908526875390625 : Int) * 45292344498131338907692733295187544854343041988501546744712757250202908569 * 3564579189639040737417289 := rfl
  have hBridge15 : (q11EdgeS004G029082P07LogP3 * (q11EdgeS004G029082P07LogY ^ 2)) = N3.frac (87546502134258867574202981372325644887838493528983629722900243477915520643199908526875390625) (161448148648001273286511252192202383775748523940121241428391717882603167098353372392657296866849441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (161448148648001273286511252192202383775748523940121241428391717882603167098353372392657296866849441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (161448148648001273286511252192202383775748523940121241428391717882603167098353372392657296866849441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (87546502134258867574202981372325644887838493528983629722900243477915520643199908526875390625 : Int) * 161448148648001273286511252192202383775748523940121241428391717882603167098353372392657296866849441 = (87546502134258867574202981372325644887838493528983629722900243477915520643199908526875390625 : Int) * 161448148648001273286511252192202383775748523940121241428391717882603167098353372392657296866849441 := rfl
  have hBridge19 : (q11EdgeS004G029082P07LogP3 * (q11EdgeS004G029082P07LogY ^ 2)) = q11EdgeS004G029082P07LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G029082P07LogY ^ 2) 3 q11EdgeS004G029082P07LogP3 q11EdgeS004G029082P07LogP4 q11EdgeS004G029082P07LogP3_exact hBridge19
theorem q11EdgeS004G029082P07LogP5_exact : (q11EdgeS004G029082P07LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G029082P07LogP5 := by
  have hBridge1 : q11EdgeS004G029082P07LogP5 = N3.frac (8468344135339733641090878023908505042594753350803484072570003963619733814494684860386806051839873915492141103515625) (575494710876415769169274467737781611371377302231667579321245299102490023419086906343412820396110374175462177396948753385449) := rfl
  have hBridge2 : q11EdgeS004G029082P07LogP4 = N3.frac (87546502134258867574202981372325644887838493528983629722900243477915520643199908526875390625) (161448148648001273286511252192202383775748523940121241428391717882603167098353372392657296866849441) := rfl
  have hBridge3 : q11EdgeS004G029082P07LogY = N3.frac (-311013936285) (1888009319267) := rfl
  have hInt4 : (1888009319267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1888009319267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3564579189639040737417289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-311013936285 : Int) * (-311013936285 : Int) * (3564579189639040737417289 : Int) = (96729668563490039601225 : Int) * 1888009319267 * 1888009319267 := rfl
  have hBridge8 : (q11EdgeS004G029082P07LogY * q11EdgeS004G029082P07LogY) = N3.frac (96729668563490039601225) (3564579189639040737417289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G029082P07LogY ^ 2) = (q11EdgeS004G029082P07LogY * q11EdgeS004G029082P07LogY) := pow_two q11EdgeS004G029082P07LogY
  have hBridge10 : (q11EdgeS004G029082P07LogY ^ 2) = N3.frac (96729668563490039601225) (3564579189639040737417289) := hBridge9.trans hBridge8
  have hInt11 : (161448148648001273286511252192202383775748523940121241428391717882603167098353372392657296866849441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3564579189639040737417289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (575494710876415769169274467737781611371377302231667579321245299102490023419086906343412820396110374175462177396948753385449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (87546502134258867574202981372325644887838493528983629722900243477915520643199908526875390625 : Int) * (96729668563490039601225 : Int) * (575494710876415769169274467737781611371377302231667579321245299102490023419086906343412820396110374175462177396948753385449 : Int) = (8468344135339733641090878023908505042594753350803484072570003963619733814494684860386806051839873915492141103515625 : Int) * 161448148648001273286511252192202383775748523940121241428391717882603167098353372392657296866849441 * 3564579189639040737417289 := rfl
  have hBridge15 : (q11EdgeS004G029082P07LogP4 * (q11EdgeS004G029082P07LogY ^ 2)) = N3.frac (8468344135339733641090878023908505042594753350803484072570003963619733814494684860386806051839873915492141103515625) (575494710876415769169274467737781611371377302231667579321245299102490023419086906343412820396110374175462177396948753385449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (575494710876415769169274467737781611371377302231667579321245299102490023419086906343412820396110374175462177396948753385449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (575494710876415769169274467737781611371377302231667579321245299102490023419086906343412820396110374175462177396948753385449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8468344135339733641090878023908505042594753350803484072570003963619733814494684860386806051839873915492141103515625 : Int) * 575494710876415769169274467737781611371377302231667579321245299102490023419086906343412820396110374175462177396948753385449 = (8468344135339733641090878023908505042594753350803484072570003963619733814494684860386806051839873915492141103515625 : Int) * 575494710876415769169274467737781611371377302231667579321245299102490023419086906343412820396110374175462177396948753385449 := rfl
  have hBridge19 : (q11EdgeS004G029082P07LogP4 * (q11EdgeS004G029082P07LogY ^ 2)) = q11EdgeS004G029082P07LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G029082P07LogY ^ 2) 4 q11EdgeS004G029082P07LogP4 q11EdgeS004G029082P07LogP5 q11EdgeS004G029082P07LogP4_exact hBridge19
theorem q11EdgeS004G029082P07LogP6_exact : (q11EdgeS004G029082P07LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G029082P07LogP6 := by
  have hBridge1 : q11EdgeS004G029082P07LogP6 = N3.frac (819140121492987074490539779518707973747825928972913718656650894884796005345583475636345300866499595430158908465397528517785103320556640625) (2051396470137408166110437847382411934440609338845609192765264996444221203763423604452180942699041636235170909862495337505940110279324922387373627761) := rfl
  have hBridge2 : q11EdgeS004G029082P07LogP5 = N3.frac (8468344135339733641090878023908505042594753350803484072570003963619733814494684860386806051839873915492141103515625) (575494710876415769169274467737781611371377302231667579321245299102490023419086906343412820396110374175462177396948753385449) := rfl
  have hBridge3 : q11EdgeS004G029082P07LogY = N3.frac (-311013936285) (1888009319267) := rfl
  have hInt4 : (1888009319267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1888009319267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3564579189639040737417289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-311013936285 : Int) * (-311013936285 : Int) * (3564579189639040737417289 : Int) = (96729668563490039601225 : Int) * 1888009319267 * 1888009319267 := rfl
  have hBridge8 : (q11EdgeS004G029082P07LogY * q11EdgeS004G029082P07LogY) = N3.frac (96729668563490039601225) (3564579189639040737417289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G029082P07LogY ^ 2) = (q11EdgeS004G029082P07LogY * q11EdgeS004G029082P07LogY) := pow_two q11EdgeS004G029082P07LogY
  have hBridge10 : (q11EdgeS004G029082P07LogY ^ 2) = N3.frac (96729668563490039601225) (3564579189639040737417289) := hBridge9.trans hBridge8
  have hInt11 : (575494710876415769169274467737781611371377302231667579321245299102490023419086906343412820396110374175462177396948753385449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3564579189639040737417289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2051396470137408166110437847382411934440609338845609192765264996444221203763423604452180942699041636235170909862495337505940110279324922387373627761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8468344135339733641090878023908505042594753350803484072570003963619733814494684860386806051839873915492141103515625 : Int) * (96729668563490039601225 : Int) * (2051396470137408166110437847382411934440609338845609192765264996444221203763423604452180942699041636235170909862495337505940110279324922387373627761 : Int) = (819140121492987074490539779518707973747825928972913718656650894884796005345583475636345300866499595430158908465397528517785103320556640625 : Int) * 575494710876415769169274467737781611371377302231667579321245299102490023419086906343412820396110374175462177396948753385449 * 3564579189639040737417289 := rfl
  have hBridge15 : (q11EdgeS004G029082P07LogP5 * (q11EdgeS004G029082P07LogY ^ 2)) = N3.frac (819140121492987074490539779518707973747825928972913718656650894884796005345583475636345300866499595430158908465397528517785103320556640625) (2051396470137408166110437847382411934440609338845609192765264996444221203763423604452180942699041636235170909862495337505940110279324922387373627761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2051396470137408166110437847382411934440609338845609192765264996444221203763423604452180942699041636235170909862495337505940110279324922387373627761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2051396470137408166110437847382411934440609338845609192765264996444221203763423604452180942699041636235170909862495337505940110279324922387373627761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (819140121492987074490539779518707973747825928972913718656650894884796005345583475636345300866499595430158908465397528517785103320556640625 : Int) * 2051396470137408166110437847382411934440609338845609192765264996444221203763423604452180942699041636235170909862495337505940110279324922387373627761 = (819140121492987074490539779518707973747825928972913718656650894884796005345583475636345300866499595430158908465397528517785103320556640625 : Int) * 2051396470137408166110437847382411934440609338845609192765264996444221203763423604452180942699041636235170909862495337505940110279324922387373627761 := rfl
  have hBridge19 : (q11EdgeS004G029082P07LogP5 * (q11EdgeS004G029082P07LogY ^ 2)) = q11EdgeS004G029082P07LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G029082P07LogY ^ 2) 5 q11EdgeS004G029082P07LogP5 q11EdgeS004G029082P07LogP6 q11EdgeS004G029082P07LogP5_exact hBridge19
def q11EdgeS004G029082P07LogPositive : QI := ⟨((3098005211 : Rat) / 8589934592), ((396544667307 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G029082P07LogPositive_exact : logPos q11EdgeS004G029082P07LogArgument q11EdgeS004G029082P07LogK = q11EdgeS004G029082P07LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G029082P07LogArgument q11EdgeS004G029082P07LogK q11EdgeS004G029082P07LogDown q11EdgeS004G029082P07LogUp q11EdgeS004G029082P07LogY q11EdgeS004G029082P07LogH0 q11EdgeS004G029082P07LogP6 q11EdgeS004G029082P07LogPositive
    q11EdgeS004G029082P07LogDown_exact q11EdgeS004G029082P07LogUp_exact q11EdgeS004G029082P07LogY_exact q11EdgeS004G029082P07LogH0_exact q11EdgeS004G029082P07LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G029082P07LogDown = N3.frac (788497691491) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G029082P07LogUp = N3.frac (197124422873) (274877906944) := rfl
  have hBridge6 : q11EdgeS004G029082P07LogY = N3.frac (-311013936285) (1888009319267) := rfl
  have hBridge7 : q11EdgeS004G029082P07LogH0 = N3.frac (44720580099289382138554936216014051490509390014475144204545690123190761222613594545677690959203782044058617279272755181156348) (44313092737484014226034134015809184075596052271838403607735888030891731803269691788442787170500498811510587659565054010679573) := rfl
  have hBridge8 : q11EdgeS004G029082P07LogP6 = N3.frac (819140121492987074490539779518707973747825928972913718656650894884796005345583475636345300866499595430158908465397528517785103320556640625) (2051396470137408166110437847382411934440609338845609192765264996444221203763423604452180942699041636235170909862495337505940110279324922387373627761) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (788497691491 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 788497691490 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G029082P07LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1888009319267 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1888009319266 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-311013936285 : Int) * 1 < (0 : Int) * 1888009319267 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 311013936284 rfl
  have hBridge16 : q11EdgeS004G029082P07LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G029082P07LogY) = N3.frac (311013936285) (1888009319267) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-311013936285) (1888009319267))
  have hInt18 : (1888009319267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (44313092737484014226034134015809184075596052271838403607735888030891731803269691788442787170500498811510587659565054010679573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (83663532053912635233189249232293746642732799317026173230069430856329631628869945158310766383752807824804047151098548364005228767792232991 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-311013936285 : Int) * (44720580099289382138554936216014051490509390014475144204545690123190761222613594545677690959203782044058617279272755181156348 : Int) * (83663532053912635233189249232293746642732799317026173230069430856329631628869945158310766383752807824804047151098548364005228767792232991 : Int) = (-13908723649628626870217541974259633206933996708156187727348760275345405211790593195204224898131725602981873857300936731048564049495287180 : Int) * 1888009319267 * 44313092737484014226034134015809184075596052271838403607735888030891731803269691788442787170500498811510587659565054010679573 := rfl
  have hBridge22 : (q11EdgeS004G029082P07LogY * q11EdgeS004G029082P07LogH0) = N3.frac (-13908723649628626870217541974259633206933996708156187727348760275345405211790593195204224898131725602981873857300936731048564049495287180) (83663532053912635233189249232293746642732799317026173230069430856329631628869945158310766383752807824804047151098548364005228767792232991) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (83663532053912635233189249232293746642732799317026173230069430856329631628869945158310766383752807824804047151098548364005228767792232991 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (83663532053912635233189249232293746642732799317026173230069430856329631628869945158310766383752807824804047151098548364005228767792232991 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-13908723649628626870217541974259633206933996708156187727348760275345405211790593195204224898131725602981873857300936731048564049495287180 : Int) * (83663532053912635233189249232293746642732799317026173230069430856329631628869945158310766383752807824804047151098548364005228767792232991 : Int) = (-27817447299257253740435083948519266413867993416312375454697520550690810423581186390408449796263451205963747714601873462097128098990574360 : Int) * 1 * 83663532053912635233189249232293746642732799317026173230069430856329631628869945158310766383752807824804047151098548364005228767792232991 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G029082P07LogY * q11EdgeS004G029082P07LogH0)) = N3.frac (-27817447299257253740435083948519266413867993416312375454697520550690810423581186390408449796263451205963747714601873462097128098990574360) (83663532053912635233189249232293746642732799317026173230069430856329631628869945158310766383752807824804047151098548364005228767792232991) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1888009319267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2051396470137408166110437847382411934440609338845609192765264996444221203763423604452180942699041636235170909862495337505940110279324922387373627761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3873055653130854685649894619379780394171791470274581551644665347259517250453348697955121612078727933281654870252890838738551401177339155940892891425033863371187 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (311013936285 : Int) * (819140121492987074490539779518707973747825928972913718656650894884796005345583475636345300866499595430158908465397528517785103320556640625 : Int) * (3873055653130854685649894619379780394171791470274581551644665347259517250453348697955121612078727933281654870252890838738551401177339155940892891425033863371187 : Int) = (254763993554507041059929287822489389712727786130852722785082037213188177221773818497711147233952660464093719924882294061626886613461744958077392578125 : Int) * 1888009319267 * 2051396470137408166110437847382411934440609338845609192765264996444221203763423604452180942699041636235170909862495337505940110279324922387373627761 := rfl
  have hBridge32 : ((-q11EdgeS004G029082P07LogY) * q11EdgeS004G029082P07LogP6) = N3.frac (254763993554507041059929287822489389712727786130852722785082037213188177221773818497711147233952660464093719924882294061626886613461744958077392578125) (3873055653130854685649894619379780394171791470274581551644665347259517250453348697955121612078727933281654870252890838738551401177339155940892891425033863371187) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1888009319267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1888009319267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3564579189639040737417289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-311013936285 : Int) * (-311013936285 : Int) * (3564579189639040737417289 : Int) = (96729668563490039601225 : Int) * 1888009319267 * 1888009319267 := rfl
  have hBridge37 : (q11EdgeS004G029082P07LogY * q11EdgeS004G029082P07LogY) = N3.frac (96729668563490039601225) (3564579189639040737417289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G029082P07LogY ^ 2) = (q11EdgeS004G029082P07LogY * q11EdgeS004G029082P07LogY) := pow_two q11EdgeS004G029082P07LogY
  have hBridge39 : (q11EdgeS004G029082P07LogY ^ 2) = N3.frac (96729668563490039601225) (3564579189639040737417289) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3564579189639040737417289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3564579189639040737417289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3564579189639040737417289 - (96729668563490039601225 : Int) * 1) * (3564579189639040737417289 : Int) = (3467849521075550697816064 : Int) * 1 * 3564579189639040737417289 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G029082P07LogY ^ 2)) = N3.frac (3467849521075550697816064) (3564579189639040737417289) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (3873055653130854685649894619379780394171791470274581551644665347259517250453348697955121612078727933281654870252890838738551401177339155940892891425033863371187 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3564579189639040737417289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (3767955059281167746723283104462050040229092924618711415763335702447915152632408826522057331917978616444417898660524241342053451984241635357590450309299292864512 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3467849521075550697816064 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (254763993554507041059929287822489389712727786130852722785082037213188177221773818497711147233952660464093719924882294061626886613461744958077392578125 : Int) * 3564579189639040737417289 * (3767955059281167746723283104462050040229092924618711415763335702447915152632408826522057331917978616444417898660524241342053451984241635357590450309299292864512 : Int) = (254763993554507041059929287822489389712727786130852722785082037213188177221773818497711147233952660464093719924882294061626886613461744958077392578125 : Int) * 3873055653130854685649894619379780394171791470274581551644665347259517250453348697955121612078727933281654870252890838738551401177339155940892891425033863371187 * (3467849521075550697816064 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G029082P07LogY) * q11EdgeS004G029082P07LogP6) / ((1 : Rat) - (q11EdgeS004G029082P07LogY ^ 2))) = N3.frac (254763993554507041059929287822489389712727786130852722785082037213188177221773818497711147233952660464093719924882294061626886613461744958077392578125) (3767955059281167746723283104462050040229092924618711415763335702447915152632408826522057331917978616444417898660524241342053451984241635357590450309299292864512) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (3767955059281167746723283104462050040229092924618711415763335702447915152632408826522057331917978616444417898660524241342053451984241635357590450309299292864512 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1883977529640583873361641552231025020114546462309355707881667851223957576316204413261028665958989308222208949330262120671026725992120817678795225154649646432256 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (254763993554507041059929287822489389712727786130852722785082037213188177221773818497711147233952660464093719924882294061626886613461744958077392578125 : Int) * (1883977529640583873361641552231025020114546462309355707881667851223957576316204413261028665958989308222208949330262120671026725992120817678795225154649646432256 : Int) = (254763993554507041059929287822489389712727786130852722785082037213188177221773818497711147233952660464093719924882294061626886613461744958077392578125 : Int) * 1 * 3767955059281167746723283104462050040229092924618711415763335702447915152632408826522057331917978616444417898660524241342053451984241635357590450309299292864512 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G029082P07LogY) * q11EdgeS004G029082P07LogP6) / ((1 : Rat) - (q11EdgeS004G029082P07LogY ^ 2)))) = N3.frac (254763993554507041059929287822489389712727786130852722785082037213188177221773818497711147233952660464093719924882294061626886613461744958077392578125) (1883977529640583873361641552231025020114546462309355707881667851223957576316204413261028665958989308222208949330262120671026725992120817678795225154649646432256) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS004G029082P07LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS004G029082P07LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS004G029082P07LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G029082P07LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((197124422873 : Int) * 1099511627776 - (788497691491 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS004G029082P07LogUp - q11EdgeS004G029082P07LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (788497691491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (788497691491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (788497691491 : Int) = (1 : Int) * 1099511627776 * (788497691491 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G029082P07LogUp - q11EdgeS004G029082P07LogDown) / q11EdgeS004G029082P07LogDown) = N3.frac (1) (788497691491) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (83663532053912635233189249232293746642732799317026173230069430856329631628869945158310766383752807824804047151098548364005228767792232991 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1883977529640583873361641552231025020114546462309355707881667851223957576316204413261028665958989308222208949330262120671026725992120817678795225154649646432256 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (145066269782324958248846399521788926548820077597820389506888424544244733376347739821099207278842176733110089098430183291669057901393302961267232336908022775283712 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-27817447299257253740435083948519266413867993416312375454697520550690810423581186390408449796263451205963747714601873462097128098990574360 : Int) * 1883977529640583873361641552231025020114546462309355707881667851223957576316204413261028665958989308222208949330262120671026725992120817678795225154649646432256 - (254763993554507041059929287822489389712727786130852722785082037213188177221773818497711147233952660464093719924882294061626886613461744958077392578125 : Int) * 83663532053912635233189249232293746642732799317026173230069430856329631628869945158310766383752807824804047151098548364005228767792232991) * (145066269782324958248846399521788926548820077597820389506888424544244733376347739821099207278842176733110089098430183291669057901393302961267232336908022775283712 : Int) = (-48233360666753646800928909470456618104632716892305473933228427232560524421093797795209099527181951657868228737845686600590969525793374395431921958923445725775145 : Int) * 83663532053912635233189249232293746642732799317026173230069430856329631628869945158310766383752807824804047151098548364005228767792232991 * 1883977529640583873361641552231025020114546462309355707881667851223957576316204413261028665958989308222208949330262120671026725992120817678795225154649646432256 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G029082P07LogY * q11EdgeS004G029082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS004G029082P07LogY) * q11EdgeS004G029082P07LogP6) / ((1 : Rat) - (q11EdgeS004G029082P07LogY ^ 2))))) = N3.frac (-48233360666753646800928909470456618104632716892305473933228427232560524421093797795209099527181951657868228737845686600590969525793374395431921958923445725775145) (145066269782324958248846399521788926548820077597820389506888424544244733376347739821099207278842176733110089098430183291669057901393302961267232336908022775283712) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G029082P07LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (145066269782324958248846399521788926548820077597820389506888424544244733376347739821099207278842176733110089098430183291669057901393302961267232336908022775283712 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (69172987834131697773383331070799315714273489760313219788974964401361815155195112143087009086056793562464756535735217710337189627358104210504165810064326656000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-48233360666753646800928909470456618104632716892305473933228427232560524421093797795209099527181951657868228737845686600590969525793374395431921958923445725775145 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 145066269782324958248846399521788926548820077597820389506888424544244733376347739821099207278842176733110089098430183291669057901393302961267232336908022775283712) * (69172987834131697773383331070799315714273489760313219788974964401361815155195112143087009086056793562464756535735217710337189627358104210504165810064326656000000000000000000000 : Int) = (24947602857214588724189117715605081821176316038011668923733884287906454411934037779880153075169079139019653033547908994606725217838175682075820476468831518936979520181694591427 : Int) * 145066269782324958248846399521788926548820077597820389506888424544244733376347739821099207278842176733110089098430183291669057901393302961267232336908022775283712 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G029082P07LogY * q11EdgeS004G029082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS004G029082P07LogY) * q11EdgeS004G029082P07LogP6) / ((1 : Rat) - (q11EdgeS004G029082P07LogY ^ 2))))) + ((q11EdgeS004G029082P07LogK : Rat) * L2.lo)) = N3.frac (24947602857214588724189117715605081821176316038011668923733884287906454411934037779880153075169079139019653033547908994606725217838175682075820476468831518936979520181694591427) (69172987834131697773383331070799315714273489760313219788974964401361815155195112143087009086056793562464756535735217710337189627358104210504165810064326656000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (83663532053912635233189249232293746642732799317026173230069430856329631628869945158310766383752807824804047151098548364005228767792232991 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1883977529640583873361641552231025020114546462309355707881667851223957576316204413261028665958989308222208949330262120671026725992120817678795225154649646432256 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (145066269782324958248846399521788926548820077597820389506888424544244733376347739821099207278842176733110089098430183291669057901393302961267232336908022775283712 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-27817447299257253740435083948519266413867993416312375454697520550690810423581186390408449796263451205963747714601873462097128098990574360 : Int) * 1883977529640583873361641552231025020114546462309355707881667851223957576316204413261028665958989308222208949330262120671026725992120817678795225154649646432256 + (254763993554507041059929287822489389712727786130852722785082037213188177221773818497711147233952660464093719924882294061626886613461744958077392578125 : Int) * 83663532053912635233189249232293746642732799317026173230069430856329631628869945158310766383752807824804047151098548364005228767792232991) * (145066269782324958248846399521788926548820077597820389506888424544244733376347739821099207278842176733110089098430183291669057901393302961267232336908022775283712 : Int) = (-48233360627519991793534825147227507779969350876545394869077107923657890690262818503055931478534434983839519026375253732159096240302833856958813235379527268743895 : Int) * 83663532053912635233189249232293746642732799317026173230069430856329631628869945158310766383752807824804047151098548364005228767792232991 * 1883977529640583873361641552231025020114546462309355707881667851223957576316204413261028665958989308222208949330262120671026725992120817678795225154649646432256 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G029082P07LogY * q11EdgeS004G029082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS004G029082P07LogY) * q11EdgeS004G029082P07LogP6) / ((1 : Rat) - (q11EdgeS004G029082P07LogY ^ 2))))) = N3.frac (-48233360627519991793534825147227507779969350876545394869077107923657890690262818503055931478534434983839519026375253732159096240302833856958813235379527268743895) (145066269782324958248846399521788926548820077597820389506888424544244733376347739821099207278842176733110089098430183291669057901393302961267232336908022775283712) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (145066269782324958248846399521788926548820077597820389506888424544244733376347739821099207278842176733110089098430183291669057901393302961267232336908022775283712 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (788497691491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (145066269782324958248846399521788926548820077597820389506888424544244733376347739821099207278842176733110089098430183291669057901393302961267232336908022775283712 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-48233360627519991793534825147227507779969350876545394869077107923657890690262818503055931478534434983839519026375253732159096240302833856958813235379527268743895 : Int) * 788497691491 + (1 : Int) * 145066269782324958248846399521788926548820077597820389506888424544244733376347739821099207278842176733110089098430183291669057901393302961267232336908022775283712) * (145066269782324958248846399521788926548820077597820389506888424544244733376347739821099207278842176733110089098430183291669057901393302961267232336908022775283712 : Int) = (-48233360627336013740906651078917632498442825565110721118480930746058311098922136753325768983101598742317386804753132116736422199626237755259912233744118750427863 : Int) * 145066269782324958248846399521788926548820077597820389506888424544244733376347739821099207278842176733110089098430183291669057901393302961267232336908022775283712 * 788497691491 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G029082P07LogY * q11EdgeS004G029082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS004G029082P07LogY) * q11EdgeS004G029082P07LogP6) / ((1 : Rat) - (q11EdgeS004G029082P07LogY ^ 2))))) + ((q11EdgeS004G029082P07LogUp - q11EdgeS004G029082P07LogDown) / q11EdgeS004G029082P07LogDown)) = N3.frac (-48233360627336013740906651078917632498442825565110721118480930746058311098922136753325768983101598742317386804753132116736422199626237755259912233744118750427863) (145066269782324958248846399521788926548820077597820389506888424544244733376347739821099207278842176733110089098430183291669057901393302961267232336908022775283712) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G029082P07LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (145066269782324958248846399521788926548820077597820389506888424544244733376347739821099207278842176733110089098430183291669057901393302961267232336908022775283712 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (69172987834131697773383331070799315714273489760313219788974964401361815155195112143087009086056793562464756535735217710337189627358104210504165810064326656000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-48233360627336013740906651078917632498442825565110721118480930746058311098922136753325768983101598742317386804753132116736422199626237755259912233744118750427863 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 145066269782324958248846399521788926548820077597820389506888424544244733376347739821099207278842176733110089098430183291669057901393302961267232336908022775283712) * (69172987834131697773383331070799315714273489760313219788974964401361815155195112143087009086056793562464756535735217710337189627358104210504165810064326656000000000000000000000 : Int) = (24947602876010380855692854526919335897389550809128183959981288655401053616797848064698599843670694975817339200488310386869974336292902293911147044634000413851868489763731574333 : Int) * 145066269782324958248846399521788926548820077597820389506888424544244733376347739821099207278842176733110089098430183291669057901393302961267232336908022775283712 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G029082P07LogY * q11EdgeS004G029082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS004G029082P07LogY) * q11EdgeS004G029082P07LogP6) / ((1 : Rat) - (q11EdgeS004G029082P07LogY ^ 2))))) + ((q11EdgeS004G029082P07LogUp - q11EdgeS004G029082P07LogDown) / q11EdgeS004G029082P07LogDown)) + ((q11EdgeS004G029082P07LogK : Rat) * L2.hi)) = N3.frac (24947602876010380855692854526919335897389550809128183959981288655401053616797848064698599843670694975817339200488310386869974336292902293911147044634000413851868489763731574333) (69172987834131697773383331070799315714273489760313219788974964401361815155195112143087009086056793562464756535735217710337189627358104210504165810064326656000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (69172987834131697773383331070799315714273489760313219788974964401361815155195112143087009086056793562464756535735217710337189627358104210504165810064326656000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (396544667008 : Int) * 69172987834131697773383331070799315714273489760313219788974964401361815155195112143087009086056793562464756535735217710337189627358104210504165810064326656000000000000000000000 ≤ (24947602857214588724189117715605081821176316038011668923733884287906454411934037779880153075169079139019653033547908994606725217838175682075820476468831518936979520181694591427 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11011723103563860142287427668395124407721713817643825056581269239037133646653022674144671562678375572084195737106989042729695028907271784219859051834756147750463497996024676352 rfl
  have hInt115 : (24947602857214588724189117715605081821176316038011668923733884287906454411934037779880153075169079139019653033547908994606725217838175682075820476468831518936979520181694591427 : Int) * 1099511627776 < ((396544667008 : Int)+1) * 69172987834131697773383331070799315714273489760313219788974964401361815155195112143087009086056793562464756535735217710337189627358104210504165810064326656000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 58161264730567837631095903402404191306551775942669394732393695162324681508542089468942337523378417990380560798628228667607494598450832426284306758229570508249536502003975323647 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G029082P07LogY * q11EdgeS004G029082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS004G029082P07LogY) * q11EdgeS004G029082P07LogP6) / ((1 : Rat) - (q11EdgeS004G029082P07LogY ^ 2))))) + ((q11EdgeS004G029082P07LogK : Rat) * L2.lo))) = N3.frac (396544667008) 1099511627776 := root129_rdn_cert (396544667008 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (69172987834131697773383331070799315714273489760313219788974964401361815155195112143087009086056793562464756535735217710337189627358104210504165810064326656000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((396544667307 : Int)-1) * 69172987834131697773383331070799315714273489760313219788974964401361815155195112143087009086056793562464756535735217710337189627358104210504165810064326656000000000000000000000 < (24947602876010380855692854526919335897389550809128183959981288655401053616797848064698599843670694975817339200488310386869974336292902293911147044634000413851868489763731574333 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 63653350381324235708882041778655966818984001705067546700920352261739560052890191101434637121398170560625560474193842297000684816317438877803120926498072583203296942803971473407 rfl
  have hInt119 : (24947602876010380855692854526919335897389550809128183959981288655401053616797848064698599843670694975817339200488310386869974336292902293911147044634000413851868489763731574333 : Int) * 1099511627776 ≤ (396544667307 : Int) * 69172987834131697773383331070799315714273489760313219788974964401361815155195112143087009086056793562464756535735217710337189627358104210504165810064326656000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5519637452807462064501289292143348895289488055245673088054612139622255102304921041652371964658623001839196061541375413336504811040665332701044883566254072796703057196028526592 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G029082P07LogY * q11EdgeS004G029082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS004G029082P07LogY) * q11EdgeS004G029082P07LogP6) / ((1 : Rat) - (q11EdgeS004G029082P07LogY ^ 2))))) + ((q11EdgeS004G029082P07LogUp - q11EdgeS004G029082P07LogDown) / q11EdgeS004G029082P07LogDown)) + ((q11EdgeS004G029082P07LogK : Rat) * L2.hi))) = N3.frac (396544667307) 1099511627776 := root129_rup_cert (396544667307 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G029082P07LogPositive.lo = N3.frac (3098005211) (8589934592) := rfl
  have hBridge122 : q11EdgeS004G029082P07LogPositive.hi = N3.frac (396544667307) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (396544667008 : Int) * 8589934592 = (3098005211 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G029082P07LogY * q11EdgeS004G029082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS004G029082P07LogY) * q11EdgeS004G029082P07LogP6) / ((1 : Rat) - (q11EdgeS004G029082P07LogY ^ 2))))) + ((q11EdgeS004G029082P07LogK : Rat) * L2.lo))) = q11EdgeS004G029082P07LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (396544667307 : Int) * 1099511627776 = (396544667307 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G029082P07LogY * q11EdgeS004G029082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS004G029082P07LogY) * q11EdgeS004G029082P07LogP6) / ((1 : Rat) - (q11EdgeS004G029082P07LogY ^ 2))))) + ((q11EdgeS004G029082P07LogUp - q11EdgeS004G029082P07LogDown) / q11EdgeS004G029082P07LogDown)) + ((q11EdgeS004G029082P07LogK : Rat) * L2.hi))) = q11EdgeS004G029082P07LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G029082P07LogValue : QI := ⟨((3098005211 : Rat) / 8589934592), ((396544667307 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G029082P07LogValue_exact : logI q11EdgeS004G029082P07LogArgument = q11EdgeS004G029082P07LogValue := by
  refine q11LogI082_exact q11EdgeS004G029082P07LogArgument q11EdgeS004G029082P07LogK q11EdgeS004G029082P07LogPositive q11EdgeS004G029082P07LogValue q11EdgeS004G029082P07LogK_exact q11EdgeS004G029082P07LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G029082P07LogArgument = N3.frac (3396128096651747451195186072388151269369) (2367846077406548375709992720615719140625) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2367846077406548375709992720615719140625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2367846077406548375709992720615719140624 rfl
  have hInt7 : (0 : Int) * 2367846077406548375709992720615719140625 < (3396128096651747451195186072388151269369 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3396128096651747451195186072388151269368 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G029082P07LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G029082P07LogPositive.lo = N3.frac (3098005211) (8589934592) := rfl
  have hBridge10 : q11EdgeS004G029082P07LogPositive.hi = N3.frac (396544667307) (1099511627776) := rfl
  have hBridge11 : q11EdgeS004G029082P07LogValue.lo = N3.frac (3098005211) (8589934592) := rfl
  have hBridge12 : q11EdgeS004G029082P07LogValue.hi = N3.frac (396544667307) (1099511627776) := rfl
  have hInt13 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3098005211 : Int) * 8589934592 = (3098005211 : Int) * 8589934592 := rfl
  have hBridge16 : q11EdgeS004G029082P07LogPositive.lo = q11EdgeS004G029082P07LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (396544667307 : Int) * 1099511627776 = (396544667307 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS004G029082P07LogPositive.hi = q11EdgeS004G029082P07LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G029082P07AtanMagnitude : Rat := ((37815294089747475787 : Rat) / 44341082864062500000)
def q11EdgeS004G029082P07AtanReduced : Rat := ((37815294089747475787 : Rat) / 44341082864062500000)
def q11EdgeS004G029082P07AtanRatio : Rat := ((18237927766802403148 : Rat) / 290810213725492427361)
def q11EdgeS004G029082P07AtanDown : Rat := ((8619373005 : Rat) / 137438953472)
def q11EdgeS004G029082P07AtanUp : Rat := ((68954984041 : Rat) / 1099511627776)
def q11EdgeS004G029082P07AtanIndex : Nat := 3
theorem q11EdgeS004G029082P07AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G029082P07AtanArgument = q11EdgeS004G029082P07AtanMagnitude := by
  have hBridge1 : q11EdgeS004G029082P07AtanArgument = N3.frac (37815294089747475787) (44341082864062500000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (44341082864062500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 44341082864062499999 rfl
  have hInt5 : (0 : Int) * 44341082864062500000 ≤ (37815294089747475787 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 37815294089747475787 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G029082P07AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G029082P07AtanMagnitude = N3.frac (37815294089747475787) (44341082864062500000) := rfl
  have hInt8 : (44341082864062500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (44341082864062500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (37815294089747475787 : Int) * 44341082864062500000 = (37815294089747475787 : Int) * 44341082864062500000 := rfl
  have hBridge11 : q11EdgeS004G029082P07AtanArgument = q11EdgeS004G029082P07AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G029082P07AtanReduced_exact : q11AtanPArg082 q11EdgeS004G029082P07AtanMagnitude = q11EdgeS004G029082P07AtanReduced := by
  have hBridge1 : q11EdgeS004G029082P07AtanMagnitude = N3.frac (37815294089747475787) (44341082864062500000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (44341082864062500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 44341082864062499999 rfl
  have hInt4 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt5 : (37815294089747475787 : Int) * 1 ≤ (1 : Int) * 44341082864062500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6525788774315024213 rfl
  have hBridge6 : q11EdgeS004G029082P07AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G029082P07AtanReduced = N3.frac (37815294089747475787) (44341082864062500000) := rfl
  have hInt8 : (44341082864062500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (44341082864062500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (37815294089747475787 : Int) * 44341082864062500000 = (37815294089747475787 : Int) * 44341082864062500000 := rfl
  have hBridge11 : q11EdgeS004G029082P07AtanMagnitude = q11EdgeS004G029082P07AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G029082P07AtanIndex_exact : atIdx q11EdgeS004G029082P07AtanReduced = q11EdgeS004G029082P07AtanIndex := by
  have hBridge1 : q11EdgeS004G029082P07AtanReduced = N3.frac (37815294089747475787) (44341082864062500000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (44341082864062500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 44341082864062499999 rfl
  have hInt12 : (1 : Int) * 44341082864062500000 ≤ (37815294089747475787 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 258181269853917306296 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G029082P07AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (44341082864062500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 44341082864062499999 rfl
  have hInt24 : (3 : Int) * 44341082864062500000 ≤ (37815294089747475787 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 169499104125792306296 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G029082P07AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt35 : 0 < (44341082864062500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 44341082864062499999 rfl
  have hInt36 : (5 : Int) * 44341082864062500000 ≤ (37815294089747475787 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 80816938397667306296 rfl
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS004G029082P07AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS004G029082P07AtanIndex]
theorem q11EdgeS004G029082P07AtanRatio_exact : (q11EdgeS004G029082P07AtanReduced - (q11EdgeS004G029082P07AtanIndex : Rat) / 4) / (1 + q11EdgeS004G029082P07AtanReduced * ((q11EdgeS004G029082P07AtanIndex : Rat) / 4)) = q11EdgeS004G029082P07AtanRatio := by
  have hBridge1 : q11EdgeS004G029082P07AtanReduced = N3.frac (37815294089747475787) (44341082864062500000) := rfl
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS004G029082P07AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS004G029082P07AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G029082P07AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G029082P07AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (44341082864062500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (44341082864062500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((37815294089747475787 : Int) * 4 - (3 : Int) * 44341082864062500000) * (44341082864062500000 : Int) = (4559481941700600787 : Int) * 44341082864062500000 * 4 := rfl
  have hBridge16 : (q11EdgeS004G029082P07AtanReduced - ((q11EdgeS004G029082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (4559481941700600787) (44341082864062500000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (44341082864062500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (59121443818750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (37815294089747475787 : Int) * (3 : Int) * (59121443818750000000 : Int) = (37815294089747475787 : Int) * 44341082864062500000 * 4 := rfl
  have hBridge22 : (q11EdgeS004G029082P07AtanReduced * ((q11EdgeS004G029082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (37815294089747475787) (59121443818750000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (59121443818750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (59121443818750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 59121443818750000000 + (37815294089747475787 : Int) * 1) * (59121443818750000000 : Int) = (96936737908497475787 : Int) * 1 * 59121443818750000000 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G029082P07AtanReduced * ((q11EdgeS004G029082P07AtanIndex : Rat) / (4 : Rat)))) = N3.frac (96936737908497475787) (59121443818750000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (44341082864062500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (59121443818750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (290810213725492427361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (96936737908497475787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (4559481941700600787 : Int) * 59121443818750000000 * (290810213725492427361 : Int) = (18237927766802403148 : Int) * 44341082864062500000 * (96936737908497475787 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G029082P07AtanReduced - ((q11EdgeS004G029082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G029082P07AtanReduced * ((q11EdgeS004G029082P07AtanIndex : Rat) / (4 : Rat))))) = N3.frac (18237927766802403148) (290810213725492427361) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G029082P07AtanRatio = N3.frac (18237927766802403148) (290810213725492427361) := rfl
  have hInt35 : (290810213725492427361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (290810213725492427361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (18237927766802403148 : Int) * 290810213725492427361 = (18237927766802403148 : Int) * 290810213725492427361 := rfl
  have hBridge38 : ((q11EdgeS004G029082P07AtanReduced - ((q11EdgeS004G029082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G029082P07AtanReduced * ((q11EdgeS004G029082P07AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G029082P07AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G029082P07AtanDown_exact : rdn q11EdgeS004G029082P07AtanRatio = q11EdgeS004G029082P07AtanDown := by
  have hBridge1 : q11EdgeS004G029082P07AtanRatio = N3.frac (18237927766802403148) (290810213725492427361) := rfl
  have hInt2 : 0 < (290810213725492427361 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (68954984040 : Int) * 290810213725492427361 ≤ (18237927766802403148 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 27699549987452320408 rfl
  have hInt4 : (18237927766802403148 : Int) * 1099511627776 < ((68954984040 : Int)+1) * 290810213725492427361 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 263110663738040106952 rfl
  have hBridge5 : (rdn q11EdgeS004G029082P07AtanRatio) = N3.frac (68954984040) 1099511627776 := root129_rdn_cert (68954984040 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G029082P07AtanDown = N3.frac (8619373005) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (68954984040 : Int) * 137438953472 = (8619373005 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G029082P07AtanRatio) = q11EdgeS004G029082P07AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G029082P07AtanUp_exact : rup q11EdgeS004G029082P07AtanRatio = q11EdgeS004G029082P07AtanUp := by
  have hBridge1 : q11EdgeS004G029082P07AtanRatio = N3.frac (18237927766802403148) (290810213725492427361) := rfl
  have hInt2 : 0 < (290810213725492427361 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((68954984041 : Int)-1) * 290810213725492427361 < (18237927766802403148 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27699549987452320407 rfl
  have hInt4 : (18237927766802403148 : Int) * 1099511627776 ≤ (68954984041 : Int) * 290810213725492427361 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 263110663738040106953 rfl
  have hBridge5 : (rup q11EdgeS004G029082P07AtanRatio) = N3.frac (68954984041) 1099511627776 := root129_rup_cert (68954984041 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G029082P07AtanUp = N3.frac (68954984041) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (68954984041 : Int) * 1099511627776 = (68954984041 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G029082P07AtanRatio) = q11EdgeS004G029082P07AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G029082P07AtanH0 : Rat := ((184935684340501911679882117614418782971380628773070700479068075863044042741536780975102809869176984439427558268673 : Rat) / (77 * 2 ^ 370))
def q11EdgeS004G029082P07AtanH1 : Rat := ((9780166342403557142057663389377710313448824769919397045929717837599683476751378420476317877 : Rat) / (231 * 2 ^ 296))
def q11EdgeS004G029082P07AtanH2 : Rat := ((517525432899666288653633186908342245624319163813928807497204866548533 : Rat) / (385 * 2 ^ 222))
def q11EdgeS004G029082P07AtanH3 : Rat := ((3912963213736102906094735324194211818080268791 : Rat) / (77 * 2 ^ 148))
def q11EdgeS004G029082P07AtanH4 : Rat := ((207115482927270484832399 : Rat) / (99 * 2 ^ 74))
def q11EdgeS004G029082P07AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G029082P07AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G029082P07AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G029082P07AtanP1 : Rat := ((74293590999322730025 : Rat) / (1 * 2 ^ 74))
def q11EdgeS004G029082P07AtanP2 : Rat := ((5519537663574647362961998244619036500625 : Rat) / (1 * 2 ^ 148))
def q11EdgeS004G029082P07AtanP3 : Rat := ((410066273682972232017706486298297560114421815639697618765625 : Rat) / (1 * 2 ^ 222))
def q11EdgeS004G029082P07AtanP4 : Rat := ((30465296019619077094954980689588496655906181741531842792029515994106045625390625 : Rat) / (1 * 2 ^ 296))
def q11EdgeS004G029082P07AtanP5 : Rat := ((2263376242154874459216478486911562496460998516786601278556906193564611203823520007316317832041015625 : Rat) / (1 * 2 ^ 370))
def q11EdgeS004G029082P07AtanP6 : Rat := ((168154348812238284958435407395784794378593739498561311615244760441792852957089382212977249339894787673160902148681640625 : Rat) / (1 * 2 ^ 444))
theorem q11EdgeS004G029082P07AtanH6_exact : hsum (-q11EdgeS004G029082P07AtanDown ^ 2) 6 0 = q11EdgeS004G029082P07AtanH6 := by
  have hBridge1 : q11EdgeS004G029082P07AtanDown = N3.frac (8619373005) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8619373005 : Int) * (8619373005 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (74293590999322730025 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS004G029082P07AtanDown * q11EdgeS004G029082P07AtanDown) = N3.frac (74293590999322730025) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G029082P07AtanDown ^ 2) = (q11EdgeS004G029082P07AtanDown * q11EdgeS004G029082P07AtanDown) := pow_two q11EdgeS004G029082P07AtanDown
  have hBridge8 : (q11EdgeS004G029082P07AtanDown ^ 2) = N3.frac (74293590999322730025) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G029082P07AtanDown ^ 2)) = N3.frac (-74293590999322730025) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (74293590999322730025) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G029082P07AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G029082P07AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G029082P07AtanH5_exact : hsum (-q11EdgeS004G029082P07AtanDown ^ 2) 5 1 = q11EdgeS004G029082P07AtanH5 := by
  have hBridge1 : q11EdgeS004G029082P07AtanDown = N3.frac (8619373005) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8619373005 : Int) * (8619373005 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (74293590999322730025 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS004G029082P07AtanDown * q11EdgeS004G029082P07AtanDown) = N3.frac (74293590999322730025) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G029082P07AtanDown ^ 2) = (q11EdgeS004G029082P07AtanDown * q11EdgeS004G029082P07AtanDown) := pow_two q11EdgeS004G029082P07AtanDown
  have hBridge8 : (q11EdgeS004G029082P07AtanDown ^ 2) = N3.frac (74293590999322730025) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G029082P07AtanDown ^ 2)) = N3.frac (-74293590999322730025) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (74293590999322730025) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G029082P07AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G029082P07AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-74293590999322730025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G029082P07AtanDown ^ 2)) * q11EdgeS004G029082P07AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G029082P07AtanDown ^ 2)) * q11EdgeS004G029082P07AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G029082P07AtanDown ^ 2)) * q11EdgeS004G029082P07AtanH6)) = q11EdgeS004G029082P07AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G029082P07AtanDown ^ 2) 5 0 q11EdgeS004G029082P07AtanH6 q11EdgeS004G029082P07AtanH5 q11EdgeS004G029082P07AtanH6_exact hBridge33
private theorem root158SharedFracBridge_23fa803204ffcc5d : q11EdgeS004G029082P07AtanH4 = N3.frac (207115482927270484832399) (((99 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS004G029082P07AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G029082P07AtanH4_exact : hsum (-q11EdgeS004G029082P07AtanDown ^ 2) 4 2 = q11EdgeS004G029082P07AtanH4 := by
  have hBridge1 : q11EdgeS004G029082P07AtanDown = N3.frac (8619373005) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8619373005 : Int) * (8619373005 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (74293590999322730025 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS004G029082P07AtanDown * q11EdgeS004G029082P07AtanDown) = N3.frac (74293590999322730025) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G029082P07AtanDown ^ 2) = (q11EdgeS004G029082P07AtanDown * q11EdgeS004G029082P07AtanDown) := pow_two q11EdgeS004G029082P07AtanDown
  have hBridge8 : (q11EdgeS004G029082P07AtanDown ^ 2) = N3.frac (74293590999322730025) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G029082P07AtanDown ^ 2)) = N3.frac (-74293590999322730025) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (74293590999322730025) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G029082P07AtanH4 = N3.frac (207115482927270484832399) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_23fa803204ffcc5d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G029082P07AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-74293590999322730025 : Int) * (1 : Int) * (((11 * 2 ^ 74 : Nat) : Int) : Int) = (-74293590999322730025 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G029082P07AtanDown ^ 2)) * q11EdgeS004G029082P07AtanH5) = N3.frac (-74293590999322730025) (((11 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 74 : Nat) : Int) + (-74293590999322730025 : Int) * 9) * (((99 * 2 ^ 74 : Nat) : Int) : Int) = (207115482927270484832399 : Int) * 9 * ((11 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G029082P07AtanDown ^ 2)) * q11EdgeS004G029082P07AtanH5)) = N3.frac (207115482927270484832399) (((99 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (207115482927270484832399 : Int) * ((99 * 2 ^ 74 : Nat) : Int) = (207115482927270484832399 : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G029082P07AtanDown ^ 2)) * q11EdgeS004G029082P07AtanH5)) = q11EdgeS004G029082P07AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G029082P07AtanDown ^ 2) 4 1 q11EdgeS004G029082P07AtanH5 q11EdgeS004G029082P07AtanH4 q11EdgeS004G029082P07AtanH5_exact hBridge33
private theorem root158SharedFracBridge_d6bff612e64ff304 : q11EdgeS004G029082P07AtanH3 = N3.frac (3912963213736102906094735324194211818080268791) (((77 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS004G029082P07AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G029082P07AtanH3_exact : hsum (-q11EdgeS004G029082P07AtanDown ^ 2) 3 3 = q11EdgeS004G029082P07AtanH3 := by
  have hBridge1 : q11EdgeS004G029082P07AtanDown = N3.frac (8619373005) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8619373005 : Int) * (8619373005 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (74293590999322730025 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS004G029082P07AtanDown * q11EdgeS004G029082P07AtanDown) = N3.frac (74293590999322730025) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G029082P07AtanDown ^ 2) = (q11EdgeS004G029082P07AtanDown * q11EdgeS004G029082P07AtanDown) := pow_two q11EdgeS004G029082P07AtanDown
  have hBridge8 : (q11EdgeS004G029082P07AtanDown ^ 2) = N3.frac (74293590999322730025) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G029082P07AtanDown ^ 2)) = N3.frac (-74293590999322730025) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (74293590999322730025) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G029082P07AtanH3 = N3.frac (3912963213736102906094735324194211818080268791) (((77 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_d6bff612e64ff304
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G029082P07AtanH4 = N3.frac (207115482927270484832399) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_23fa803204ffcc5d
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-74293590999322730025 : Int) * (207115482927270484832399 : Int) * (((11 * 2 ^ 148 : Nat) : Int) : Int) = (-1709705886469538116507298827414258138897775 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G029082P07AtanDown ^ 2)) * q11EdgeS004G029082P07AtanH4) = N3.frac (-1709705886469538116507298827414258138897775) (((11 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 148 : Nat) : Int) + (-1709705886469538116507298827414258138897775 : Int) * 7) * (((77 * 2 ^ 148 : Nat) : Int) : Int) = (3912963213736102906094735324194211818080268791 : Int) * 7 * ((11 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G029082P07AtanDown ^ 2)) * q11EdgeS004G029082P07AtanH4)) = N3.frac (3912963213736102906094735324194211818080268791) (((77 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (3912963213736102906094735324194211818080268791 : Int) * ((77 * 2 ^ 148 : Nat) : Int) = (3912963213736102906094735324194211818080268791 : Int) * ((77 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G029082P07AtanDown ^ 2)) * q11EdgeS004G029082P07AtanH4)) = q11EdgeS004G029082P07AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G029082P07AtanDown ^ 2) 3 2 q11EdgeS004G029082P07AtanH4 q11EdgeS004G029082P07AtanH3 q11EdgeS004G029082P07AtanH4_exact hBridge33
private theorem root158SharedFracBridge_9dfd91f32a888798 : q11EdgeS004G029082P07AtanH2 = N3.frac (517525432899666288653633186908342245624319163813928807497204866548533) (((385 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS004G029082P07AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G029082P07AtanH2_exact : hsum (-q11EdgeS004G029082P07AtanDown ^ 2) 2 4 = q11EdgeS004G029082P07AtanH2 := by
  have hBridge1 : q11EdgeS004G029082P07AtanDown = N3.frac (8619373005) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8619373005 : Int) * (8619373005 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (74293590999322730025 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS004G029082P07AtanDown * q11EdgeS004G029082P07AtanDown) = N3.frac (74293590999322730025) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G029082P07AtanDown ^ 2) = (q11EdgeS004G029082P07AtanDown * q11EdgeS004G029082P07AtanDown) := pow_two q11EdgeS004G029082P07AtanDown
  have hBridge8 : (q11EdgeS004G029082P07AtanDown ^ 2) = N3.frac (74293590999322730025) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G029082P07AtanDown ^ 2)) = N3.frac (-74293590999322730025) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (74293590999322730025) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G029082P07AtanH2 = N3.frac (517525432899666288653633186908342245624319163813928807497204866548533) (((385 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_9dfd91f32a888798
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G029082P07AtanH3 = N3.frac (3912963213736102906094735324194211818080268791) (((77 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_d6bff612e64ff304
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-74293590999322730025 : Int) * (3912963213736102906094735324194211818080268791 : Int) * (((77 * 2 ^ 222 : Nat) : Int) : Int) = (-290708088596705478741370703357128968639173263995442552807926149775 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((77 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G029082P07AtanDown ^ 2)) * q11EdgeS004G029082P07AtanH3) = N3.frac (-290708088596705478741370703357128968639173263995442552807926149775) (((77 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 222 : Nat) : Int) + (-290708088596705478741370703357128968639173263995442552807926149775 : Int) * 5) * (((385 * 2 ^ 222 : Nat) : Int) : Int) = (517525432899666288653633186908342245624319163813928807497204866548533 : Int) * 5 * ((77 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G029082P07AtanDown ^ 2)) * q11EdgeS004G029082P07AtanH3)) = N3.frac (517525432899666288653633186908342245624319163813928807497204866548533) (((385 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (517525432899666288653633186908342245624319163813928807497204866548533 : Int) * ((385 * 2 ^ 222 : Nat) : Int) = (517525432899666288653633186908342245624319163813928807497204866548533 : Int) * ((385 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G029082P07AtanDown ^ 2)) * q11EdgeS004G029082P07AtanH3)) = q11EdgeS004G029082P07AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G029082P07AtanDown ^ 2) 2 3 q11EdgeS004G029082P07AtanH3 q11EdgeS004G029082P07AtanH2 q11EdgeS004G029082P07AtanH3_exact hBridge33
private theorem root158SharedFracBridge_9b6eca1b5108f12f : q11EdgeS004G029082P07AtanH1 = N3.frac (9780166342403557142057663389377710313448824769919397045929717837599683476751378420476317877) (((231 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS004G029082P07AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G029082P07AtanH1_exact : hsum (-q11EdgeS004G029082P07AtanDown ^ 2) 1 5 = q11EdgeS004G029082P07AtanH1 := by
  have hBridge1 : q11EdgeS004G029082P07AtanDown = N3.frac (8619373005) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8619373005 : Int) * (8619373005 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (74293590999322730025 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS004G029082P07AtanDown * q11EdgeS004G029082P07AtanDown) = N3.frac (74293590999322730025) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G029082P07AtanDown ^ 2) = (q11EdgeS004G029082P07AtanDown * q11EdgeS004G029082P07AtanDown) := pow_two q11EdgeS004G029082P07AtanDown
  have hBridge8 : (q11EdgeS004G029082P07AtanDown ^ 2) = N3.frac (74293590999322730025) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G029082P07AtanDown ^ 2)) = N3.frac (-74293590999322730025) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (74293590999322730025) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G029082P07AtanH1 = N3.frac (9780166342403557142057663389377710313448824769919397045929717837599683476751378420476317877) (((231 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_9b6eca1b5108f12f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G029082P07AtanH2 = N3.frac (517525432899666288653633186908342245624319163813928807497204866548533) (((385 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_9dfd91f32a888798
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((77 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-74293590999322730025 : Int) * (517525432899666288653633186908342245624319163813928807497204866548533 : Int) * (((77 * 2 ^ 296 : Nat) : Int) : Int) = (-7689764568719049369743828697474028870455624865973720085569358306092176119893159343760665 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((385 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G029082P07AtanDown ^ 2)) * q11EdgeS004G029082P07AtanH2) = N3.frac (-7689764568719049369743828697474028870455624865973720085569358306092176119893159343760665) (((77 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((231 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 296 : Nat) : Int) + (-7689764568719049369743828697474028870455624865973720085569358306092176119893159343760665 : Int) * 3) * (((231 * 2 ^ 296 : Nat) : Int) : Int) = (9780166342403557142057663389377710313448824769919397045929717837599683476751378420476317877 : Int) * 3 * ((77 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G029082P07AtanDown ^ 2)) * q11EdgeS004G029082P07AtanH2)) = N3.frac (9780166342403557142057663389377710313448824769919397045929717837599683476751378420476317877) (((231 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((231 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt31 : (((231 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt32 : (9780166342403557142057663389377710313448824769919397045929717837599683476751378420476317877 : Int) * ((231 * 2 ^ 296 : Nat) : Int) = (9780166342403557142057663389377710313448824769919397045929717837599683476751378420476317877 : Int) * ((231 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G029082P07AtanDown ^ 2)) * q11EdgeS004G029082P07AtanH2)) = q11EdgeS004G029082P07AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G029082P07AtanDown ^ 2) 1 4 q11EdgeS004G029082P07AtanH2 q11EdgeS004G029082P07AtanH1 q11EdgeS004G029082P07AtanH2_exact hBridge33
private theorem root158SharedFracBridge_fdbc59bd9116dc2a : q11EdgeS004G029082P07AtanH0 = N3.frac (184935684340501911679882117614418782971380628773070700479068075863044042741536780975102809869176984439427558268673) (((77 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS004G029082P07AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G029082P07AtanH0_exact : hsum (-q11EdgeS004G029082P07AtanDown ^ 2) 0 6 = q11EdgeS004G029082P07AtanH0 := by
  have hBridge1 : q11EdgeS004G029082P07AtanDown = N3.frac (8619373005) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8619373005 : Int) * (8619373005 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (74293590999322730025 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS004G029082P07AtanDown * q11EdgeS004G029082P07AtanDown) = N3.frac (74293590999322730025) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G029082P07AtanDown ^ 2) = (q11EdgeS004G029082P07AtanDown * q11EdgeS004G029082P07AtanDown) := pow_two q11EdgeS004G029082P07AtanDown
  have hBridge8 : (q11EdgeS004G029082P07AtanDown ^ 2) = N3.frac (74293590999322730025) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G029082P07AtanDown ^ 2)) = N3.frac (-74293590999322730025) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (74293590999322730025) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G029082P07AtanH0 = N3.frac (184935684340501911679882117614418782971380628773070700479068075863044042741536780975102809869176984439427558268673) (((77 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_fdbc59bd9116dc2a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G029082P07AtanH1 = N3.frac (9780166342403557142057663389377710313448824769919397045929717837599683476751378420476317877) (((231 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_9b6eca1b5108f12f
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((231 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt22 : (((77 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-74293590999322730025 : Int) * (9780166342403557142057663389377710313448824769919397045929717837599683476751378420476317877 : Int) * (((77 * 2 ^ 370 : Nat) : Int) : Int) = (-242201226049290672747648481226862963137188843252504686460402660327574470699865575122928755465258257234450718975 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((231 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G029082P07AtanDown ^ 2)) * q11EdgeS004G029082P07AtanH1) = N3.frac (-242201226049290672747648481226862963137188843252504686460402660327574470699865575122928755465258257234450718975) (((77 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((77 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 370 : Nat) : Int) + (-242201226049290672747648481226862963137188843252504686460402660327574470699865575122928755465258257234450718975 : Int) * 1) * (((77 * 2 ^ 370 : Nat) : Int) : Int) = (184935684340501911679882117614418782971380628773070700479068075863044042741536780975102809869176984439427558268673 : Int) * 1 * ((77 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G029082P07AtanDown ^ 2)) * q11EdgeS004G029082P07AtanH1)) = N3.frac (184935684340501911679882117614418782971380628773070700479068075863044042741536780975102809869176984439427558268673) (((77 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (184935684340501911679882117614418782971380628773070700479068075863044042741536780975102809869176984439427558268673 : Int) * ((77 * 2 ^ 370 : Nat) : Int) = (184935684340501911679882117614418782971380628773070700479068075863044042741536780975102809869176984439427558268673 : Int) * ((77 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G029082P07AtanDown ^ 2)) * q11EdgeS004G029082P07AtanH1)) = q11EdgeS004G029082P07AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G029082P07AtanDown ^ 2) 0 5 q11EdgeS004G029082P07AtanH1 q11EdgeS004G029082P07AtanH0 q11EdgeS004G029082P07AtanH1_exact hBridge33
theorem q11EdgeS004G029082P07AtanP0_exact : (q11EdgeS004G029082P07AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G029082P07AtanP0 := by
  have hBridge1 : q11EdgeS004G029082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G029082P07AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_21fee32abaabd5c4 : q11EdgeS004G029082P07AtanP1 = N3.frac (74293590999322730025) (((1 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS004G029082P07AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G029082P07AtanP1_exact : (q11EdgeS004G029082P07AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G029082P07AtanP1 := by
  have hBridge1 : q11EdgeS004G029082P07AtanP1 = N3.frac (74293590999322730025) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_21fee32abaabd5c4
  have hBridge2 : q11EdgeS004G029082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G029082P07AtanDown = N3.frac (8619373005) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (8619373005 : Int) * (8619373005 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (74293590999322730025 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS004G029082P07AtanDown * q11EdgeS004G029082P07AtanDown) = N3.frac (74293590999322730025) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G029082P07AtanDown ^ 2) = (q11EdgeS004G029082P07AtanDown * q11EdgeS004G029082P07AtanDown) := pow_two q11EdgeS004G029082P07AtanDown
  have hBridge10 : (q11EdgeS004G029082P07AtanDown ^ 2) = N3.frac (74293590999322730025) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (74293590999322730025 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (74293590999322730025 : Int) * 1 * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G029082P07AtanP0 * (q11EdgeS004G029082P07AtanDown ^ 2)) = N3.frac (74293590999322730025) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (74293590999322730025 : Int) * ((1 * 2 ^ 74 : Nat) : Int) = (74293590999322730025 : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G029082P07AtanP0 * (q11EdgeS004G029082P07AtanDown ^ 2)) = q11EdgeS004G029082P07AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G029082P07AtanDown ^ 2) 0 q11EdgeS004G029082P07AtanP0 q11EdgeS004G029082P07AtanP1 q11EdgeS004G029082P07AtanP0_exact hBridge19
private theorem root158SharedFracBridge_0542c2f000970e09 : q11EdgeS004G029082P07AtanP2 = N3.frac (5519537663574647362961998244619036500625) (((1 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS004G029082P07AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G029082P07AtanP2_exact : (q11EdgeS004G029082P07AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G029082P07AtanP2 := by
  have hBridge1 : q11EdgeS004G029082P07AtanP2 = N3.frac (5519537663574647362961998244619036500625) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_0542c2f000970e09
  have hBridge2 : q11EdgeS004G029082P07AtanP1 = N3.frac (74293590999322730025) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_21fee32abaabd5c4
  have hBridge3 : q11EdgeS004G029082P07AtanDown = N3.frac (8619373005) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (8619373005 : Int) * (8619373005 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (74293590999322730025 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS004G029082P07AtanDown * q11EdgeS004G029082P07AtanDown) = N3.frac (74293590999322730025) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G029082P07AtanDown ^ 2) = (q11EdgeS004G029082P07AtanDown * q11EdgeS004G029082P07AtanDown) := pow_two q11EdgeS004G029082P07AtanDown
  have hBridge10 : (q11EdgeS004G029082P07AtanDown ^ 2) = N3.frac (74293590999322730025) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (74293590999322730025 : Int) * (74293590999322730025 : Int) * (((1 * 2 ^ 148 : Nat) : Int) : Int) = (5519537663574647362961998244619036500625 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G029082P07AtanP1 * (q11EdgeS004G029082P07AtanDown ^ 2)) = N3.frac (5519537663574647362961998244619036500625) (((1 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5519537663574647362961998244619036500625 : Int) * ((1 * 2 ^ 148 : Nat) : Int) = (5519537663574647362961998244619036500625 : Int) * ((1 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G029082P07AtanP1 * (q11EdgeS004G029082P07AtanDown ^ 2)) = q11EdgeS004G029082P07AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G029082P07AtanDown ^ 2) 1 q11EdgeS004G029082P07AtanP1 q11EdgeS004G029082P07AtanP2 q11EdgeS004G029082P07AtanP1_exact hBridge19
private theorem root158SharedFracBridge_02d946884ce7b681 : q11EdgeS004G029082P07AtanP3 = N3.frac (410066273682972232017706486298297560114421815639697618765625) (((1 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS004G029082P07AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G029082P07AtanP3_exact : (q11EdgeS004G029082P07AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G029082P07AtanP3 := by
  have hBridge1 : q11EdgeS004G029082P07AtanP3 = N3.frac (410066273682972232017706486298297560114421815639697618765625) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_02d946884ce7b681
  have hBridge2 : q11EdgeS004G029082P07AtanP2 = N3.frac (5519537663574647362961998244619036500625) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_0542c2f000970e09
  have hBridge3 : q11EdgeS004G029082P07AtanDown = N3.frac (8619373005) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (8619373005 : Int) * (8619373005 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (74293590999322730025 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS004G029082P07AtanDown * q11EdgeS004G029082P07AtanDown) = N3.frac (74293590999322730025) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G029082P07AtanDown ^ 2) = (q11EdgeS004G029082P07AtanDown * q11EdgeS004G029082P07AtanDown) := pow_two q11EdgeS004G029082P07AtanDown
  have hBridge10 : (q11EdgeS004G029082P07AtanDown ^ 2) = N3.frac (74293590999322730025) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5519537663574647362961998244619036500625 : Int) * (74293590999322730025 : Int) * (((1 * 2 ^ 222 : Nat) : Int) : Int) = (410066273682972232017706486298297560114421815639697618765625 : Int) * ((1 * 2 ^ 148 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G029082P07AtanP2 * (q11EdgeS004G029082P07AtanDown ^ 2)) = N3.frac (410066273682972232017706486298297560114421815639697618765625) (((1 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (410066273682972232017706486298297560114421815639697618765625 : Int) * ((1 * 2 ^ 222 : Nat) : Int) = (410066273682972232017706486298297560114421815639697618765625 : Int) * ((1 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G029082P07AtanP2 * (q11EdgeS004G029082P07AtanDown ^ 2)) = q11EdgeS004G029082P07AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G029082P07AtanDown ^ 2) 2 q11EdgeS004G029082P07AtanP2 q11EdgeS004G029082P07AtanP3 q11EdgeS004G029082P07AtanP2_exact hBridge19
private theorem root158SharedFracBridge_02f7847ec1a4b559 : q11EdgeS004G029082P07AtanP4 = N3.frac (30465296019619077094954980689588496655906181741531842792029515994106045625390625) (((1 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS004G029082P07AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G029082P07AtanP4_exact : (q11EdgeS004G029082P07AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G029082P07AtanP4 := by
  have hBridge1 : q11EdgeS004G029082P07AtanP4 = N3.frac (30465296019619077094954980689588496655906181741531842792029515994106045625390625) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_02f7847ec1a4b559
  have hBridge2 : q11EdgeS004G029082P07AtanP3 = N3.frac (410066273682972232017706486298297560114421815639697618765625) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_02d946884ce7b681
  have hBridge3 : q11EdgeS004G029082P07AtanDown = N3.frac (8619373005) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (8619373005 : Int) * (8619373005 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (74293590999322730025 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS004G029082P07AtanDown * q11EdgeS004G029082P07AtanDown) = N3.frac (74293590999322730025) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G029082P07AtanDown ^ 2) = (q11EdgeS004G029082P07AtanDown * q11EdgeS004G029082P07AtanDown) := pow_two q11EdgeS004G029082P07AtanDown
  have hBridge10 : (q11EdgeS004G029082P07AtanDown ^ 2) = N3.frac (74293590999322730025) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (410066273682972232017706486298297560114421815639697618765625 : Int) * (74293590999322730025 : Int) * (((1 * 2 ^ 296 : Nat) : Int) : Int) = (30465296019619077094954980689588496655906181741531842792029515994106045625390625 : Int) * ((1 * 2 ^ 222 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G029082P07AtanP3 * (q11EdgeS004G029082P07AtanDown ^ 2)) = N3.frac (30465296019619077094954980689588496655906181741531842792029515994106045625390625) (((1 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (30465296019619077094954980689588496655906181741531842792029515994106045625390625 : Int) * ((1 * 2 ^ 296 : Nat) : Int) = (30465296019619077094954980689588496655906181741531842792029515994106045625390625 : Int) * ((1 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G029082P07AtanP3 * (q11EdgeS004G029082P07AtanDown ^ 2)) = q11EdgeS004G029082P07AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G029082P07AtanDown ^ 2) 3 q11EdgeS004G029082P07AtanP3 q11EdgeS004G029082P07AtanP4 q11EdgeS004G029082P07AtanP3_exact hBridge19
private theorem root158SharedFracBridge_48d26f72e6b493dd : q11EdgeS004G029082P07AtanP5 = N3.frac (2263376242154874459216478486911562496460998516786601278556906193564611203823520007316317832041015625) (((1 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS004G029082P07AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G029082P07AtanP5_exact : (q11EdgeS004G029082P07AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G029082P07AtanP5 := by
  have hBridge1 : q11EdgeS004G029082P07AtanP5 = N3.frac (2263376242154874459216478486911562496460998516786601278556906193564611203823520007316317832041015625) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_48d26f72e6b493dd
  have hBridge2 : q11EdgeS004G029082P07AtanP4 = N3.frac (30465296019619077094954980689588496655906181741531842792029515994106045625390625) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_02f7847ec1a4b559
  have hBridge3 : q11EdgeS004G029082P07AtanDown = N3.frac (8619373005) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (8619373005 : Int) * (8619373005 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (74293590999322730025 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS004G029082P07AtanDown * q11EdgeS004G029082P07AtanDown) = N3.frac (74293590999322730025) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G029082P07AtanDown ^ 2) = (q11EdgeS004G029082P07AtanDown * q11EdgeS004G029082P07AtanDown) := pow_two q11EdgeS004G029082P07AtanDown
  have hBridge10 : (q11EdgeS004G029082P07AtanDown ^ 2) = N3.frac (74293590999322730025) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (30465296019619077094954980689588496655906181741531842792029515994106045625390625 : Int) * (74293590999322730025 : Int) * (((1 * 2 ^ 370 : Nat) : Int) : Int) = (2263376242154874459216478486911562496460998516786601278556906193564611203823520007316317832041015625 : Int) * ((1 * 2 ^ 296 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G029082P07AtanP4 * (q11EdgeS004G029082P07AtanDown ^ 2)) = N3.frac (2263376242154874459216478486911562496460998516786601278556906193564611203823520007316317832041015625) (((1 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2263376242154874459216478486911562496460998516786601278556906193564611203823520007316317832041015625 : Int) * ((1 * 2 ^ 370 : Nat) : Int) = (2263376242154874459216478486911562496460998516786601278556906193564611203823520007316317832041015625 : Int) * ((1 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G029082P07AtanP4 * (q11EdgeS004G029082P07AtanDown ^ 2)) = q11EdgeS004G029082P07AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G029082P07AtanDown ^ 2) 4 q11EdgeS004G029082P07AtanP4 q11EdgeS004G029082P07AtanP5 q11EdgeS004G029082P07AtanP4_exact hBridge19
private theorem root158SharedFracBridge_6d001d58dd3bbd6b : q11EdgeS004G029082P07AtanP6 = N3.frac (168154348812238284958435407395784794378593739498561311615244760441792852957089382212977249339894787673160902148681640625) (((1 * 2 ^ 444 : Nat) : Int)) := by simp only [q11EdgeS004G029082P07AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G029082P07AtanP6_exact : (q11EdgeS004G029082P07AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G029082P07AtanP6 := by
  have hBridge1 : q11EdgeS004G029082P07AtanP6 = N3.frac (168154348812238284958435407395784794378593739498561311615244760441792852957089382212977249339894787673160902148681640625) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_6d001d58dd3bbd6b
  have hBridge2 : q11EdgeS004G029082P07AtanP5 = N3.frac (2263376242154874459216478486911562496460998516786601278556906193564611203823520007316317832041015625) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_48d26f72e6b493dd
  have hBridge3 : q11EdgeS004G029082P07AtanDown = N3.frac (8619373005) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (8619373005 : Int) * (8619373005 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (74293590999322730025 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS004G029082P07AtanDown * q11EdgeS004G029082P07AtanDown) = N3.frac (74293590999322730025) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G029082P07AtanDown ^ 2) = (q11EdgeS004G029082P07AtanDown * q11EdgeS004G029082P07AtanDown) := pow_two q11EdgeS004G029082P07AtanDown
  have hBridge10 : (q11EdgeS004G029082P07AtanDown ^ 2) = N3.frac (74293590999322730025) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2263376242154874459216478486911562496460998516786601278556906193564611203823520007316317832041015625 : Int) * (74293590999322730025 : Int) * (((1 * 2 ^ 444 : Nat) : Int) : Int) = (168154348812238284958435407395784794378593739498561311615244760441792852957089382212977249339894787673160902148681640625 : Int) * ((1 * 2 ^ 370 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G029082P07AtanP5 * (q11EdgeS004G029082P07AtanDown ^ 2)) = N3.frac (168154348812238284958435407395784794378593739498561311615244760441792852957089382212977249339894787673160902148681640625) (((1 * 2 ^ 444 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (168154348812238284958435407395784794378593739498561311615244760441792852957089382212977249339894787673160902148681640625 : Int) * ((1 * 2 ^ 444 : Nat) : Int) = (168154348812238284958435407395784794378593739498561311615244760441792852957089382212977249339894787673160902148681640625 : Int) * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G029082P07AtanP5 * (q11EdgeS004G029082P07AtanDown ^ 2)) = q11EdgeS004G029082P07AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G029082P07AtanDown ^ 2) 5 q11EdgeS004G029082P07AtanP5 q11EdgeS004G029082P07AtanP6 q11EdgeS004G029082P07AtanP5_exact hBridge19
def q11EdgeS004G029082P07AtanSeries : QI := ⟨((391434792814178895588419931501422357957057911849876748390843590250085212581182687105253350251821070025433788800579967676910150779242645945550108455 : Rat) / (1001 * 2 ^ 481)), ((391434792819863224754811362898986364526729493994279557618644359037227577674842261718981006810762163950861368408632539512634976524990040264243415257 : Rat) / (1001 * 2 ^ 481))⟩
def q11EdgeS004G029082P07AtanShifted : QI := ⟨((2104353807986031296187034033839109178970445396246691840238536076100546182498079598762138058891966944521577572628791468049476059378130707290667698801464018305452627 : Rat) / (477313995361328125 * 2 ^ 481)), ((2104353807988741795556007371010328348118364831651683337360303817432007916000314823889786245947582495848762455949783786566201026982697496144184274447535421402215853 : Rat) / (477313995361328125 * 2 ^ 481))⟩
def q11EdgeS004G029082P07AtanPositive : QI := ⟨((2104353807986031296187034033839109178970445396246691840238536076100546182498079598762138058891966944521577572628791468049476059378130707290667698801464018305452627 : Rat) / (477313995361328125 * 2 ^ 481)), ((2104353807988741795556007371010328348118364831651683337360303817432007916000314823889786245947582495848762455949783786566201026982697496144184274447535421402215853 : Rat) / (477313995361328125 * 2 ^ 481))⟩
def q11EdgeS004G029082P07AtanValue : QI := ⟨((194100436697 : Rat) / 274877906944), ((388200873395 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_fd9bf67ffaf12a3a : q11EdgeS004G029082P07AtanSeries.lo = N3.frac (391434792814178895588419931501422357957057911849876748390843590250085212581182687105253350251821070025433788800579967676910150779242645945550108455) (((1001 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS004G029082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9a1abbdc6609a12a : q11EdgeS004G029082P07AtanSeries.hi = N3.frac (391434792819863224754811362898986364526729493994279557618644359037227577674842261718981006810762163950861368408632539512634976524990040264243415257) (((1001 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS004G029082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G029082P07AtanSeries_exact : atser q11EdgeS004G029082P07AtanRatio = q11EdgeS004G029082P07AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G029082P07AtanRatio q11EdgeS004G029082P07AtanDown q11EdgeS004G029082P07AtanUp q11EdgeS004G029082P07AtanH0 q11EdgeS004G029082P07AtanP6 q11EdgeS004G029082P07AtanSeries
    q11EdgeS004G029082P07AtanDown_exact q11EdgeS004G029082P07AtanUp_exact q11EdgeS004G029082P07AtanH0_exact q11EdgeS004G029082P07AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G029082P07AtanDown = N3.frac (8619373005) (137438953472) := rfl
  have hBridge5 : q11EdgeS004G029082P07AtanUp = N3.frac (68954984041) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G029082P07AtanH0 = N3.frac (184935684340501911679882117614418782971380628773070700479068075863044042741536780975102809869176984439427558268673) (((77 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_fdbc59bd9116dc2a
  have hBridge7 : q11EdgeS004G029082P07AtanP6 = N3.frac (168154348812238284958435407395784794378593739498561311615244760441792852957089382212977249339894787673160902148681640625) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_6d001d58dd3bbd6b
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt10 : (0 : Int) * 137438953472 ≤ (8619373005 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8619373005 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G029082P07AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((77 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt14 : (((77 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt15 : (8619373005 : Int) * (184935684340501911679882117614418782971380628773070700479068075863044042741536780975102809869176984439427558268673 : Int) * (((77 * 2 ^ 407 : Nat) : Int) : Int) = (1594029645265723405684470126147956256708471879226531866665719940651213899132468322151398736486031681244506953394064593372365 : Int) * 137438953472 * ((77 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G029082P07AtanDown * q11EdgeS004G029082P07AtanH0) = N3.frac (1594029645265723405684470126147956256708471879226531866665719940651213899132468322151398736486031681244506953394064593372365) (((77 * 2 ^ 407 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (8619373005 : Int) * (168154348812238284958435407395784794378593739498561311615244760441792852957089382212977249339894787673160902148681640625 : Int) * (((1 * 2 ^ 481 : Nat) : Int) : Int) = (1449385054825560486998235697543404807456326628095901605673833634619681190580270644418663263639443202410249843001793029542236328125 : Int) * 137438953472 * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G029082P07AtanDown * q11EdgeS004G029082P07AtanP6) = N3.frac (1449385054825560486998235697543404807456326628095901605673833634619681190580270644418663263639443202410249843001793029542236328125) (((1 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1449385054825560486998235697543404807456326628095901605673833634619681190580270644418663263639443202410249843001793029542236328125 : Int) * 1 * (((13 * 2 ^ 481 : Nat) : Int) : Int) = (1449385054825560486998235697543404807456326628095901605673833634619681190580270644418663263639443202410249843001793029542236328125 : Int) * ((1 * 2 ^ 481 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G029082P07AtanDown * q11EdgeS004G029082P07AtanP6) / (13 : Rat)) = N3.frac (1449385054825560486998235697543404807456326628095901605673833634619681190580270644418663263639443202410249843001793029542236328125) (((13 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((77 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt30 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((1001 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt32 : ((1594029645265723405684470126147956256708471879226531866665719940651213899132468322151398736486031681244506953394064593372365 : Int) * ((13 * 2 ^ 481 : Nat) : Int) - (1449385054825560486998235697543404807456326628095901605673833634619681190580270644418663263639443202410249843001793029542236328125 : Int) * ((77 * 2 ^ 407 : Nat) : Int)) * (((1001 * 2 ^ 481 : Nat) : Int) : Int) = (391434792814178895588419931501422357957057911849876748390843590250085212581182687105253350251821070025433788800579967676910150779242645945550108455 : Int) * ((77 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G029082P07AtanDown * q11EdgeS004G029082P07AtanH0) - ((q11EdgeS004G029082P07AtanDown * q11EdgeS004G029082P07AtanP6) / (13 : Rat))) = N3.frac (391434792814178895588419931501422357957057911849876748390843590250085212581182687105253350251821070025433788800579967676910150779242645945550108455) (((1001 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((77 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt35 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((1001 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt37 : ((1594029645265723405684470126147956256708471879226531866665719940651213899132468322151398736486031681244506953394064593372365 : Int) * ((13 * 2 ^ 481 : Nat) : Int) + (1449385054825560486998235697543404807456326628095901605673833634619681190580270644418663263639443202410249843001793029542236328125 : Int) * ((77 * 2 ^ 407 : Nat) : Int)) * (((1001 * 2 ^ 481 : Nat) : Int) : Int) = (391434792814179118793718374637737355685355333534217096665144317018932486351562418536156699613500310499576389274833138855385973055369195449944639705 : Int) * ((77 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G029082P07AtanDown * q11EdgeS004G029082P07AtanH0) + ((q11EdgeS004G029082P07AtanDown * q11EdgeS004G029082P07AtanP6) / (13 : Rat))) = N3.frac (391434792814179118793718374637737355685355333534217096665144317018932486351562418536156699613500310499576389274833138855385973055369195449944639705) (((1001 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((68954984041 : Int) * 137438953472 - (8619373005 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge43 : (q11EdgeS004G029082P07AtanUp - q11EdgeS004G029082P07AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((1001 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((1001 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt47 : ((391434792814179118793718374637737355685355333534217096665144317018932486351562418536156699613500310499576389274833138855385973055369195449944639705 : Int) * 1099511627776 + (1 : Int) * ((1001 * 2 ^ 481 : Nat) : Int)) * (((1001 * 2 ^ 481 : Nat) : Int) : Int) = (391434792819863224754811362898986364526729493994279557618644359037227577674842261718981006810762163950861368408632539512634976524990040264243415257 : Int) * ((1001 * 2 ^ 481 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G029082P07AtanDown * q11EdgeS004G029082P07AtanH0) + ((q11EdgeS004G029082P07AtanDown * q11EdgeS004G029082P07AtanP6) / (13 : Rat))) + (q11EdgeS004G029082P07AtanUp - q11EdgeS004G029082P07AtanDown)) = N3.frac (391434792819863224754811362898986364526729493994279557618644359037227577674842261718981006810762163950861368408632539512634976524990040264243415257) (((1001 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G029082P07AtanSeries.lo = N3.frac (391434792814178895588419931501422357957057911849876748390843590250085212581182687105253350251821070025433788800579967676910150779242645945550108455) (((1001 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_fd9bf67ffaf12a3a
  have hBridge52 : q11EdgeS004G029082P07AtanSeries.hi = N3.frac (391434792819863224754811362898986364526729493994279557618644359037227577674842261718981006810762163950861368408632539512634976524990040264243415257) (((1001 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_9a1abbdc6609a12a
  have hInt53 : (((1001 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt54 : (((1001 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt55 : (391434792814178895588419931501422357957057911849876748390843590250085212581182687105253350251821070025433788800579967676910150779242645945550108455 : Int) * ((1001 * 2 ^ 481 : Nat) : Int) = (391434792814178895588419931501422357957057911849876748390843590250085212581182687105253350251821070025433788800579967676910150779242645945550108455 : Int) * ((1001 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G029082P07AtanDown * q11EdgeS004G029082P07AtanH0) - ((q11EdgeS004G029082P07AtanDown * q11EdgeS004G029082P07AtanP6) / (13 : Rat))) = q11EdgeS004G029082P07AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((1001 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt58 : (((1001 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt59 : (391434792819863224754811362898986364526729493994279557618644359037227577674842261718981006810762163950861368408632539512634976524990040264243415257 : Int) * ((1001 * 2 ^ 481 : Nat) : Int) = (391434792819863224754811362898986364526729493994279557618644359037227577674842261718981006810762163950861368408632539512634976524990040264243415257 : Int) * ((1001 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G029082P07AtanDown * q11EdgeS004G029082P07AtanH0) + ((q11EdgeS004G029082P07AtanDown * q11EdgeS004G029082P07AtanP6) / (13 : Rat))) + (q11EdgeS004G029082P07AtanUp - q11EdgeS004G029082P07AtanDown)) = q11EdgeS004G029082P07AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_57beeb4048dfdba2 : q11EdgeS004G029082P07AtanShifted.lo = N3.frac (2104353807986031296187034033839109178970445396246691840238536076100546182498079598762138058891966944521577572628791468049476059378130707290667698801464018305452627) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS004G029082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0f613a241f56fa37 : q11EdgeS004G029082P07AtanShifted.hi = N3.frac (2104353807988741795556007371010328348118364831651683337360303817432007916000314823889786245947582495848762455949783786566201026982697496144184274447535421402215853) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS004G029082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G029082P07AtanShifted_exact : atanS q11EdgeS004G029082P07AtanReduced = q11EdgeS004G029082P07AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G029082P07AtanReduced q11EdgeS004G029082P07AtanRatio q11EdgeS004G029082P07AtanIndex q11EdgeS004G029082P07AtanSeries q11EdgeS004G029082P07AtanShifted
    q11EdgeS004G029082P07AtanIndex_exact q11EdgeS004G029082P07AtanRatio_exact q11EdgeS004G029082P07AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G029082P07AtanSeries.lo = N3.frac (391434792814178895588419931501422357957057911849876748390843590250085212581182687105253350251821070025433788800579967676910150779242645945550108455) (((1001 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_fd9bf67ffaf12a3a
  have hBridge9 : q11EdgeS004G029082P07AtanSeries.hi = N3.frac (391434792819863224754811362898986364526729493994279557618644359037227577674842261718981006810762163950861368408632539512634976524990040264243415257) (((1001 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_9a1abbdc6609a12a
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((1001 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt12 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((643501108793284386802 : Int) * ((1001 * 2 ^ 481 : Nat) : Int) + (391434792814178895588419931501422357957057911849876748390843590250085212581182687105253350251821070025433788800579967676910150779242645945550108455 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) = (2104353807986031296187034033839109178970445396246691840238536076100546182498079598762138058891966944521577572628791468049476059378130707290667698801464018305452627 : Int) * 1000000000000000000000 * ((1001 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS004G029082P07AtanSeries.lo) = N3.frac (2104353807986031296187034033839109178970445396246691840238536076100546182498079598762138058891966944521577572628791468049476059378130707290667698801464018305452627) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((1001 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt17 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((643501108793284386803 : Int) * ((1001 * 2 ^ 481 : Nat) : Int) + (391434792819863224754811362898986364526729493994279557618644359037227577674842261718981006810762163950861368408632539512634976524990040264243415257 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) = (2104353807988741795556007371010328348118364831651683337360303817432007916000314823889786245947582495848762455949783786566201026982697496144184274447535421402215853 : Int) * 1000000000000000000000 * ((1001 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS004G029082P07AtanSeries.hi) = N3.frac (2104353807988741795556007371010328348118364831651683337360303817432007916000314823889786245947582495848762455949783786566201026982697496144184274447535421402215853) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G029082P07AtanShifted.lo = N3.frac (2104353807986031296187034033839109178970445396246691840238536076100546182498079598762138058891966944521577572628791468049476059378130707290667698801464018305452627) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_57beeb4048dfdba2
  have hBridge21 : q11EdgeS004G029082P07AtanShifted.hi = N3.frac (2104353807988741795556007371010328348118364831651683337360303817432007916000314823889786245947582495848762455949783786566201026982697496144184274447535421402215853) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_0f613a241f56fa37
  have hInt22 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (2104353807986031296187034033839109178970445396246691840238536076100546182498079598762138058891966944521577572628791468049476059378130707290667698801464018305452627 : Int) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) = (2104353807986031296187034033839109178970445396246691840238536076100546182498079598762138058891966944521577572628791468049476059378130707290667698801464018305452627 : Int) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS004G029082P07AtanSeries.lo) = q11EdgeS004G029082P07AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt27 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt28 : (2104353807988741795556007371010328348118364831651683337360303817432007916000314823889786245947582495848762455949783786566201026982697496144184274447535421402215853 : Int) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) = (2104353807988741795556007371010328348118364831651683337360303817432007916000314823889786245947582495848762455949783786566201026982697496144184274447535421402215853 : Int) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS004G029082P07AtanSeries.hi) = q11EdgeS004G029082P07AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G029082P07AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_c176e811a8b83fbc : q11EdgeS004G029082P07AtanPositive.lo = N3.frac (2104353807986031296187034033839109178970445396246691840238536076100546182498079598762138058891966944521577572628791468049476059378130707290667698801464018305452627) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS004G029082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8b49d496f8831a5c : q11EdgeS004G029082P07AtanPositive.hi = N3.frac (2104353807988741795556007371010328348118364831651683337360303817432007916000314823889786245947582495848762455949783786566201026982697496144184274447535421402215853) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS004G029082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G029082P07AtanPositive_exact : atanP q11EdgeS004G029082P07AtanMagnitude = q11EdgeS004G029082P07AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G029082P07AtanMagnitude q11EdgeS004G029082P07AtanReduced q11EdgeS004G029082P07AtanShifted q11EdgeS004G029082P07AtanPositive
    q11EdgeS004G029082P07AtanReduced_exact q11EdgeS004G029082P07AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G029082P07AtanMagnitude = N3.frac (37815294089747475787) (44341082864062500000) := rfl
  have hInt5 : 0 < (44341082864062500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 44341082864062499999 rfl
  have hInt6 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt7 : (37815294089747475787 : Int) * 1 ≤ (1 : Int) * 44341082864062500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6525788774315024213 rfl
  have hBridge8 : q11EdgeS004G029082P07AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G029082P07AtanShifted.lo = N3.frac (2104353807986031296187034033839109178970445396246691840238536076100546182498079598762138058891966944521577572628791468049476059378130707290667698801464018305452627) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_57beeb4048dfdba2
  have hBridge10 : q11EdgeS004G029082P07AtanShifted.hi = N3.frac (2104353807988741795556007371010328348118364831651683337360303817432007916000314823889786245947582495848762455949783786566201026982697496144184274447535421402215853) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_0f613a241f56fa37
  have hBridge11 : q11EdgeS004G029082P07AtanPositive.lo = N3.frac (2104353807986031296187034033839109178970445396246691840238536076100546182498079598762138058891966944521577572628791468049476059378130707290667698801464018305452627) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_c176e811a8b83fbc
  have hBridge12 : q11EdgeS004G029082P07AtanPositive.hi = N3.frac (2104353807988741795556007371010328348118364831651683337360303817432007916000314823889786245947582495848762455949783786566201026982697496144184274447535421402215853) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_8b49d496f8831a5c
  have hInt13 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt14 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt15 : (2104353807986031296187034033839109178970445396246691840238536076100546182498079598762138058891966944521577572628791468049476059378130707290667698801464018305452627 : Int) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) = (2104353807986031296187034033839109178970445396246691840238536076100546182498079598762138058891966944521577572628791468049476059378130707290667698801464018305452627 : Int) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS004G029082P07AtanShifted.lo = q11EdgeS004G029082P07AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt19 : (2104353807988741795556007371010328348118364831651683337360303817432007916000314823889786245947582495848762455949783786566201026982697496144184274447535421402215853 : Int) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) = (2104353807988741795556007371010328348118364831651683337360303817432007916000314823889786245947582495848762455949783786566201026982697496144184274447535421402215853 : Int) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS004G029082P07AtanShifted.hi = q11EdgeS004G029082P07AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS004G029082P07AtanValue_exact : atanI q11EdgeS004G029082P07AtanArgument = q11EdgeS004G029082P07AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G029082P07AtanArgument q11EdgeS004G029082P07AtanMagnitude q11EdgeS004G029082P07AtanPositive q11EdgeS004G029082P07AtanValue
    q11EdgeS004G029082P07AtanMagnitude_exact q11EdgeS004G029082P07AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G029082P07AtanArgument = N3.frac (37815294089747475787) (44341082864062500000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (44341082864062500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 44341082864062499999 rfl
  have hInt7 : (0 : Int) * 44341082864062500000 ≤ (37815294089747475787 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 37815294089747475787 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G029082P07AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G029082P07AtanPositive.lo = N3.frac (2104353807986031296187034033839109178970445396246691840238536076100546182498079598762138058891966944521577572628791468049476059378130707290667698801464018305452627) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_c176e811a8b83fbc
  have hBridge10 : q11EdgeS004G029082P07AtanPositive.hi = N3.frac (2104353807988741795556007371010328348118364831651683337360303817432007916000314823889786245947582495848762455949783786566201026982697496144184274447535421402215853) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_8b49d496f8831a5c
  have hInt11 : 0 < ((477313995361328125 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt12 : (776401746788 : Int) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) ≤ (2104353807986031296187034033839109178970445396246691840238536076100546182498079598762138058891966944521577572628791468049476059378130707290667698801464018305452627 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2538525493151107937573958014327119017969252147774332351786501392410544409512165646156168675631881580977175300406358048309117532865518056708699018922079089225367552 rfl
  have hInt13 : (2104353807986031296187034033839109178970445396246691840238536076100546182498079598762138058891966944521577572628791468049476059378130707290667698801464018305452627 : Int) * 1099511627776 < ((776401746788 : Int)+1) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 441583052978412691939762333099256821315975380614297677901395447289198013124424725681853946635417559124244871381407482771455953133558379898276981077920910774632447 rfl
  have hBridge14 : (rdn q11EdgeS004G029082P07AtanPositive.lo) = N3.frac (776401746788) 1099511627776 := root129_rdn_cert (776401746788 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((776401746790 : Int)-1) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) < (2104353807988741795556007371010328348118364831651683337360303817432007916000314823889786245947582495848762455949783786566201026982697496144184274447535421402215853 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2538642520287282091130313555183920524533111415179770476061008717208167701421850806493333534777310660840651972535127528626641550505744530511130297368460945342332927 rfl
  have hInt17 : (2104353807988741795556007371010328348118364831651683337360303817432007916000314823889786245947582495848762455949783786566201026982697496144184274447535421402215853 : Int) * 1099511627776 ≤ (776401746790 : Int) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 441466025842238538383406792242455314752116113208859553626888122491574721214739565344689087489988479260768199252638002453931935493331906095845702631539054657667072 rfl
  have hBridge18 : (rup q11EdgeS004G029082P07AtanPositive.hi) = N3.frac (776401746790) 1099511627776 := root129_rup_cert (776401746790 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G029082P07AtanValue.lo = N3.frac (194100436697) (274877906944) := rfl
  have hBridge20 : q11EdgeS004G029082P07AtanValue.hi = N3.frac (388200873395) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (776401746788 : Int) * 274877906944 = (194100436697 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G029082P07AtanPositive.lo) = q11EdgeS004G029082P07AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (776401746790 : Int) * 549755813888 = (388200873395 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G029082P07AtanPositive.hi) = q11EdgeS004G029082P07AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G029082P07 : EV := ⟨⟨((444232359 : Rat) / 68719476736), ((7107717863 : Rat) / 1099511627776)⟩, ⟨((3098005211 : Rat) / 17179869184), ((396544667307 : Rat) / 2199023255552)⟩, ⟨((194100436697 : Rat) / 274877906944), ((388200873395 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS004G029082P07AtU_exact : edge q11EdgeS004G029082P07U q11EdgeS004G029082Y = q11EdgeS004G029082P07 := by
  refine q11Edge082_exact q11EdgeS004G029082P07U q11EdgeS004G029082Y q11EdgeS004G029082P07LogArgument q11EdgeS004G029082P07AtanArgument q11EdgeS004G029082P07LogValue q11EdgeS004G029082P07AtanValue q11EdgeS004G029082P07
    q11EdgeS004G029082P07LogArgument_exact q11EdgeS004G029082P07AtanArgument_exact q11EdgeS004G029082P07LogValue_exact q11EdgeS004G029082P07AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G029082P07U = N3.frac (37815294089747475787) (48660518671778955625) := rfl
  have hBridge5 : q11EdgeS004G029082Y = N3.frac (70945732582500000) (77856829874846329) := rfl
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
  have hInt17 : 0 < (48660518671778955625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 48660518671778955624 rfl
  have hInt18 : (0 : Int) * 48660518671778955625 ≤ (37815294089747475787 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 37815294089747475787 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G029082P07U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (77856829874846329 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 77856829874846328 rfl
  have hInt22 : (0 : Int) * 77856829874846329 ≤ (70945732582500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 70945732582500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G029082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G029082P07LogValue.lo = N3.frac (3098005211) (8589934592) := rfl
  have hBridge25 : q11EdgeS004G029082P07LogValue.hi = N3.frac (396544667307) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (3098005211 : Int) * (17179869184 : Int) = (3098005211 : Int) * 2 * 8589934592 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G029082P07LogValue.lo) = N3.frac (3098005211) (17179869184) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (396544667307 : Int) * (2199023255552 : Int) = (396544667307 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G029082P07LogValue.hi) = N3.frac (396544667307) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G029082P07AtanValue.lo = N3.frac (194100436697) (274877906944) := rfl
  have hBridge37 : q11EdgeS004G029082P07AtanValue.hi = N3.frac (388200873395) (549755813888) := rfl
  have hInt38 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((3098005211 : Int) * 1 - (1 : Int) * 17179869184) * (17179869184 : Int) = (-14081863973 : Int) * 17179869184 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G029082P07LogValue.lo) - (1 : Rat)) = N3.frac (-14081863973) (17179869184) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (48660518671778955625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (835981345206751890201640960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (37815294089747475787 : Int) * (-14081863973 : Int) * (835981345206751890201640960000 : Int) = (-532509827470814807952645121751 : Int) * 48660518671778955625 * 17179869184 := rfl
  have hBridge47 : (q11EdgeS004G029082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G029082P07LogValue.lo) - (1 : Rat))) = N3.frac (-532509827470814807952645121751) (835981345206751890201640960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (77856829874846329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (668785076165401512161312768 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (70945732582500000 : Int) * (194100436697 : Int) * (668785076165401512161312768 : Int) = (430331177376619736875078125 : Int) * 77856829874846329 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS004G029082Y * q11EdgeS004G029082P07AtanValue.lo) = N3.frac (430331177376619736875078125) (668785076165401512161312768) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (835981345206751890201640960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (668785076165401512161312768 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (835981345206751890201640960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-532509827470814807952645121751 : Int) * 668785076165401512161312768 + (430331177376619736875078125 : Int) * 835981345206751890201640960000) * (835981345206751890201640960000 : Int) = (5404144249959863141202534499 : Int) * 835981345206751890201640960000 * 668785076165401512161312768 := rfl
  have hBridge57 : ((q11EdgeS004G029082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G029082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS004G029082Y * q11EdgeS004G029082P07AtanValue.lo)) = N3.frac (5404144249959863141202534499) (835981345206751890201640960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((396544667307 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1802478588245 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G029082P07LogValue.hi) - (1 : Rat)) = N3.frac (-1802478588245) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (48660518671778955625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (21401122437292848389162008576000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (37815294089747475787 : Int) * (-1802478588245 : Int) * (21401122437292848389162008576000 : Int) = (-13632251580991504497020816064763 : Int) * 48660518671778955625 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS004G029082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G029082P07LogValue.hi) - (1 : Rat))) = N3.frac (-13632251580991504497020816064763) (21401122437292848389162008576000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (77856829874846329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1337570152330803024322625536 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (70945732582500000 : Int) * (388200873395 : Int) * (1337570152330803024322625536 : Int) = (860662354755456527893359375 : Int) * 77856829874846329 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS004G029082Y * q11EdgeS004G029082P07AtanValue.hi) = N3.frac (860662354755456527893359375) (1337570152330803024322625536) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (21401122437292848389162008576000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1337570152330803024322625536 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (21401122437292848389162008576000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-13632251580991504497020816064763 : Int) * 1337570152330803024322625536 + (860662354755456527893359375 : Int) * 21401122437292848389162008576000) * (21401122437292848389162008576000 : Int) = (138346095095799949272933935237 : Int) * 21401122437292848389162008576000 * 1337570152330803024322625536 := rfl
  have hBridge77 : ((q11EdgeS004G029082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G029082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS004G029082Y * q11EdgeS004G029082P07AtanValue.hi)) = N3.frac (138346095095799949272933935237) (21401122437292848389162008576000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (835981345206751890201640960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (7107717744 : Int) * 835981345206751890201640960000 ≤ (5404144249959863141202534499 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 30659986458040051783092404224 rfl
  have hInt80 : (5404144249959863141202534499 : Int) * 1099511627776 < ((7107717744 : Int)+1) * 835981345206751890201640960000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 805321358748711838418548555775 rfl
  have hBridge81 : (rdn ((q11EdgeS004G029082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G029082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS004G029082Y * q11EdgeS004G029082P07AtanValue.lo))) = N3.frac (7107717744) 1099511627776 := root129_rdn_cert (7107717744 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (21401122437292848389162008576000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((7107717863 : Int)-1) * 21401122437292848389162008576000 < (138346095095799949272933935237 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 840939465437083264310849830911 rfl
  have hInt84 : (138346095095799949272933935237 : Int) * 1099511627776 ≤ (7107717863 : Int) * 21401122437292848389162008576000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 20560182971855765124851158745088 rfl
  have hBridge85 : (rup ((q11EdgeS004G029082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G029082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS004G029082Y * q11EdgeS004G029082P07AtanValue.hi))) = N3.frac (7107717863) 1099511627776 := root129_rup_cert (7107717863 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G029082P07.g.lo = N3.frac (444232359) (68719476736) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (7107717744 : Int) * 68719476736 = (444232359 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G029082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G029082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS004G029082Y * q11EdgeS004G029082P07AtanValue.lo))) = q11EdgeS004G029082P07.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G029082P07.g.hi = N3.frac (7107717863) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7107717863 : Int) * 1099511627776 = (7107717863 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G029082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G029082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS004G029082Y * q11EdgeS004G029082P07AtanValue.hi))) = q11EdgeS004G029082P07.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G029082P07.l.lo = N3.frac (3098005211) (17179869184) := rfl
  have hInt97 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (3098005211 : Int) * 17179869184 = (3098005211 : Int) * 17179869184 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G029082P07LogValue.lo) = q11EdgeS004G029082P07.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G029082P07.l.hi = N3.frac (396544667307) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (396544667307 : Int) * 2199023255552 = (396544667307 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G029082P07LogValue.hi) = q11EdgeS004G029082P07.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G029082P07.a.lo = N3.frac (194100436697) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (194100436697 : Int) * 274877906944 = (194100436697 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS004G029082P07AtanValue.lo = q11EdgeS004G029082P07.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G029082P07.a.hi = N3.frac (388200873395) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (388200873395 : Int) * 549755813888 = (388200873395 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS004G029082P07AtanValue.hi = q11EdgeS004G029082P07.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G029082P07_exact : edge (q11EdgeS004G029082X - pinnedEdge 7) q11EdgeS004G029082Y = q11EdgeS004G029082P07 := by
  rw [q11EdgeS004G029082P07U_exact]
  exact q11EdgeS004G029082P07AtU_exact

end Li2Lean.P0.Q11Data
end
