/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G010.Coordinates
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
def q11EdgeS002G010082F04U : Rat := ((55419402651670529021 : Rat) / 8038669054133645000)
def q11EdgeS002G010082F04LogArgument : Rat := ((3072932465362244445365409278510003218441 : Rat) / 64620200161885910767461520986025000000)
def q11EdgeS002G010082F04AtanArgument : Rat := ((55419402651670529021 : Rat) / 1273685634000000000)
theorem q11EdgeS002G010082F04U_exact : q11EdgeS002G010082X + frequencyEdge 4 = q11EdgeS002G010082F04U := by
  have hBridge1 : q11EdgeS002G010082X = N3.frac (19245391908069126521) (8038669054133645000) := rfl
  have hBridge2 : frequencyEdge 4 = N3.frac (9) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (8038669054133645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8038669054133645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((19245391908069126521 : Int) * 2 + (9 : Int) * 8038669054133645000) * (8038669054133645000 : Int) = (55419402651670529021 : Int) * 8038669054133645000 * 2 := rfl
  have hBridge7 : (q11EdgeS002G010082X + frequencyEdge 4) = N3.frac (55419402651670529021) (8038669054133645000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G010082F04U = N3.frac (55419402651670529021) (8038669054133645000) := rfl
  have hInt9 : (8038669054133645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (8038669054133645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (55419402651670529021 : Int) * 8038669054133645000 = (55419402651670529021 : Int) * 8038669054133645000 := rfl
  have hBridge12 : (q11EdgeS002G010082X + frequencyEdge 4) = q11EdgeS002G010082F04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G010082F04LogArgument_exact : q11EdgeS002G010082F04U ^ 2 + q11EdgeS002G010082Y ^ 2 = q11EdgeS002G010082F04LogArgument := by
  have hBridge1 : q11EdgeS002G010082F04U = N3.frac (55419402651670529021) (8038669054133645000) := rfl
  have hInt2 : (8038669054133645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (8038669054133645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (64620200161885910767461520986025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (55419402651670529021 : Int) * (55419402651670529021 : Int) * (64620200161885910767461520986025000000 : Int) = (3071310190267986463409409278510003218441 : Int) * 8038669054133645000 * 8038669054133645000 := rfl
  have hBridge6 : (q11EdgeS002G010082F04U * q11EdgeS002G010082F04U) = N3.frac (3071310190267986463409409278510003218441) (64620200161885910767461520986025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G010082F04U ^ 2) = (q11EdgeS002G010082F04U * q11EdgeS002G010082F04U) := pow_two q11EdgeS002G010082F04U
  have hBridge8 : (q11EdgeS002G010082F04U ^ 2) = N3.frac (3071310190267986463409409278510003218441) (64620200161885910767461520986025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G010082Y = N3.frac (254737126800000) (1607733810826729) := rfl
  have hInt10 : (1607733810826729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1607733810826729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2584808006475436430698460839441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (254737126800000 : Int) * (254737126800000 : Int) * (2584808006475436430698460839441 : Int) = (64891003770319278240000000000 : Int) * 1607733810826729 * 1607733810826729 := rfl
  have hBridge14 : (q11EdgeS002G010082Y * q11EdgeS002G010082Y) = N3.frac (64891003770319278240000000000) (2584808006475436430698460839441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G010082Y ^ 2) = (q11EdgeS002G010082Y * q11EdgeS002G010082Y) := pow_two q11EdgeS002G010082Y
  have hBridge16 : (q11EdgeS002G010082Y ^ 2) = N3.frac (64891003770319278240000000000) (2584808006475436430698460839441) := hBridge15.trans hBridge14
  have hInt17 : (64620200161885910767461520986025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2584808006475436430698460839441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (64620200161885910767461520986025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((3071310190267986463409409278510003218441 : Int) * 2584808006475436430698460839441 + (64891003770319278240000000000 : Int) * 64620200161885910767461520986025000000) * (64620200161885910767461520986025000000 : Int) = (3072932465362244445365409278510003218441 : Int) * 64620200161885910767461520986025000000 * 2584808006475436430698460839441 := rfl
  have hBridge21 : ((q11EdgeS002G010082F04U ^ 2) + (q11EdgeS002G010082Y ^ 2)) = N3.frac (3072932465362244445365409278510003218441) (64620200161885910767461520986025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G010082F04LogArgument = N3.frac (3072932465362244445365409278510003218441) (64620200161885910767461520986025000000) := rfl
  have hInt23 : (64620200161885910767461520986025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (64620200161885910767461520986025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3072932465362244445365409278510003218441 : Int) * 64620200161885910767461520986025000000 = (3072932465362244445365409278510003218441 : Int) * 64620200161885910767461520986025000000 := rfl
  have hBridge26 : ((q11EdgeS002G010082F04U ^ 2) + (q11EdgeS002G010082Y ^ 2)) = q11EdgeS002G010082F04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G010082F04AtanArgument_exact : q11EdgeS002G010082F04U / q11EdgeS002G010082Y = q11EdgeS002G010082F04AtanArgument := by
  have hBridge1 : q11EdgeS002G010082F04U = N3.frac (55419402651670529021) (8038669054133645000) := rfl
  have hBridge2 : q11EdgeS002G010082Y = N3.frac (254737126800000) (1607733810826729) := rfl
  have hInt3 : (8038669054133645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1607733810826729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1273685634000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (254737126800000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (55419402651670529021 : Int) * 1607733810826729 * (1273685634000000000 : Int) = (55419402651670529021 : Int) * 8038669054133645000 * (254737126800000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G010082F04U / q11EdgeS002G010082Y) = N3.frac (55419402651670529021) (1273685634000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G010082F04AtanArgument = N3.frac (55419402651670529021) (1273685634000000000) := rfl
  have hInt10 : (1273685634000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1273685634000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (55419402651670529021 : Int) * 1273685634000000000 = (55419402651670529021 : Int) * 1273685634000000000 := rfl
  have hBridge13 : (q11EdgeS002G010082F04U / q11EdgeS002G010082Y) = q11EdgeS002G010082F04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G010082F04LogK : Int := 6
def q11EdgeS002G010082F04LogDown : Rat := ((816967103691 : Rat) / 1099511627776)
def q11EdgeS002G010082F04LogUp : Rat := ((204241775923 : Rat) / 274877906944)
def q11EdgeS002G010082F04LogY : Rat := ((-282544524085 : Rat) / 1916478731467)
theorem q11EdgeS002G010082F04LogK_exact : logRed q11EdgeS002G010082F04LogArgument = q11EdgeS002G010082F04LogK := by
  have hBridge1 : q11EdgeS002G010082F04LogArgument = N3.frac (3072932465362244445365409278510003218441) (64620200161885910767461520986025000000) := rfl
  have hInt2 : (64620200161885910767461520986025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (539113318729789718896095390345791161 : Int) * 3072932465362244445365409278510003218441 + (-25636856826251052742311979573385354418 : Int) * 64620200161885910767461520986025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G010082F04LogArgument.num = (3072932465362244445365409278510003218441 : Int) ∧ q11EdgeS002G010082F04LogArgument.den = (64620200161885910767461520986025000000 : Nat) := N3.canonical hInt2 (539113318729789718896095390345791161) (-25636856826251052742311979573385354418) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 131 ≤ 3072932465362244445365409278510003218441 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (3072932465362244445365409278510003218441 : Nat) < 2 ^ (131 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 3072932465362244445365409278510003218441 = 131 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 125 ≤ 64620200161885910767461520986025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (64620200161885910767461520986025000000 : Nat) < 2 ^ (125 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 64620200161885910767461520986025000000 = 125 := N3.log2 hInt8 hInt9
  have hBridge11 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt12 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt13 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge14 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (6 : Int) = (64 : Rat) := hBridge14
  have hBridge16 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge15.trans hBridge11
  have hInt17 : (64620200161885910767461520986025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4135692810360698289117537343105600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3072932465362244445365409278510003218441 : Int) * 1 * (4135692810360698289117537343105600000000 : Int) = (3072932465362244445365409278510003218441 : Int) * 64620200161885910767461520986025000000 * (64 : Int) := rfl
  have hBridge22 : (q11EdgeS002G010082F04LogArgument / pow2z (6 : Int)) = N3.frac (3072932465362244445365409278510003218441) (4135692810360698289117537343105600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (4135692810360698289117537343105600000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4135692810360698289117537343105599999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (3072932465362244445365409278510003218441 : Int) * 3 ≤ (4 : Int) * 4135692810360698289117537343105600000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7323973845356059820373921536892390344677 rfl
  have hBridge42 : (q11EdgeS002G010082F04LogArgument / pow2z (6 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (4135692810360698289117537343105600000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4135692810360698289117537343105599999999 rfl
  have hInt45 : (2 : Int) * 4135692810360698289117537343105600000000 ≤ (3072932465362244445365409278510003218441 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 947411775365336757861153149318809655323 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G010082F04LogArgument / pow2z (6 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (131 : Int) - 125 = 6 := rfl
  have he : (Nat.log2 q11EdgeS002G010082F04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G010082F04LogArgument.den : Int) = 6 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 3072932465362244445365409278510003218441 : Int) - (Nat.log2 64620200161885910767461520986025000000 : Int)) = 6
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G010082F04LogArgument (6) he hBridge42 hBridge46
theorem q11EdgeS002G010082F04LogDown_exact : rdn (q11EdgeS002G010082F04LogArgument / pow2z q11EdgeS002G010082F04LogK) = q11EdgeS002G010082F04LogDown := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G010082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS002G010082F04LogK]
  have hBridge8 : pow2z q11EdgeS002G010082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G010082F04LogArgument = N3.frac (3072932465362244445365409278510003218441) (64620200161885910767461520986025000000) := rfl
  have hInt10 : (64620200161885910767461520986025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4135692810360698289117537343105600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3072932465362244445365409278510003218441 : Int) * 1 * (4135692810360698289117537343105600000000 : Int) = (3072932465362244445365409278510003218441 : Int) * 64620200161885910767461520986025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS002G010082F04LogArgument / pow2z q11EdgeS002G010082F04LogK) = N3.frac (3072932465362244445365409278510003218441) (4135692810360698289117537343105600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (4135692810360698289117537343105600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (816967103691 : Int) * 4135692810360698289117537343105600000000 ≤ (3072932465362244445365409278510003218441 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 86329339882027467470015444293211017216 rfl
  have hInt18 : (3072932465362244445365409278510003218441 : Int) * 1099511627776 < ((816967103691 : Int)+1) * 4135692810360698289117537343105600000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4049363470478670821647521898812388982783 rfl
  have hBridge19 : (rdn (q11EdgeS002G010082F04LogArgument / pow2z q11EdgeS002G010082F04LogK)) = N3.frac (816967103691) 1099511627776 := root129_rdn_cert (816967103691 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G010082F04LogDown = N3.frac (816967103691) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (816967103691 : Int) * 1099511627776 = (816967103691 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G010082F04LogArgument / pow2z q11EdgeS002G010082F04LogK)) = q11EdgeS002G010082F04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G010082F04LogUp_exact : rup (q11EdgeS002G010082F04LogArgument / pow2z q11EdgeS002G010082F04LogK) = q11EdgeS002G010082F04LogUp := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G010082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS002G010082F04LogK]
  have hBridge8 : pow2z q11EdgeS002G010082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G010082F04LogArgument = N3.frac (3072932465362244445365409278510003218441) (64620200161885910767461520986025000000) := rfl
  have hInt10 : (64620200161885910767461520986025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4135692810360698289117537343105600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3072932465362244445365409278510003218441 : Int) * 1 * (4135692810360698289117537343105600000000 : Int) = (3072932465362244445365409278510003218441 : Int) * 64620200161885910767461520986025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS002G010082F04LogArgument / pow2z q11EdgeS002G010082F04LogK) = N3.frac (3072932465362244445365409278510003218441) (4135692810360698289117537343105600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (4135692810360698289117537343105600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((816967103692 : Int)-1) * 4135692810360698289117537343105600000000 < (3072932465362244445365409278510003218441 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 86329339882027467470015444293211017215 rfl
  have hInt18 : (3072932465362244445365409278510003218441 : Int) * 1099511627776 ≤ (816967103692 : Int) * 4135692810360698289117537343105600000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4049363470478670821647521898812388982784 rfl
  have hBridge19 : (rup (q11EdgeS002G010082F04LogArgument / pow2z q11EdgeS002G010082F04LogK)) = N3.frac (816967103692) 1099511627776 := root129_rup_cert (816967103692 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G010082F04LogUp = N3.frac (204241775923) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (816967103692 : Int) * 274877906944 = (204241775923 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G010082F04LogArgument / pow2z q11EdgeS002G010082F04LogK)) = q11EdgeS002G010082F04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G010082F04LogY_exact : logCoordinate q11EdgeS002G010082F04LogDown = q11EdgeS002G010082F04LogY := by
  have hBridge1 : q11EdgeS002G010082F04LogDown = N3.frac (816967103691) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((816967103691 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-282544524085 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G010082F04LogDown - (1 : Rat)) = N3.frac (-282544524085) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((816967103691 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1916478731467 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G010082F04LogDown + (1 : Rat)) = N3.frac (1916478731467) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1916478731467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1916478731467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-282544524085 : Int) * 1099511627776 * (1916478731467 : Int) = (-282544524085 : Int) * 1099511627776 * (1916478731467 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G010082F04LogDown - (1 : Rat)) / (q11EdgeS002G010082F04LogDown + (1 : Rat))) = N3.frac (-282544524085) (1916478731467) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G010082F04LogDown = ((q11EdgeS002G010082F04LogDown - (1 : Rat)) / (q11EdgeS002G010082F04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G010082F04LogDown = N3.frac (-282544524085) (1916478731467) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G010082F04LogY = N3.frac (-282544524085) (1916478731467) := rfl
  have hInt23 : (1916478731467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1916478731467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-282544524085 : Int) * 1916478731467 = (-282544524085 : Int) * 1916478731467 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G010082F04LogDown = q11EdgeS002G010082F04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G010082F04LogH0 : Rat := ((466605462584657348714679646673318589253200514096733854261476760566728959791725117404271651659062337928592267339544229402735132 : Rat) / 463205037701989562259047621010505056068734875983358142075814725826166922651520224825459093042665405363043299746655848051378157)
def q11EdgeS002G010082F04LogH1 : Rat := ((42595075848046875391777153412120881500174382056638451376740516941186829501849354577330552073114603111 : Rat) / 126114570779339305237043298008491441578696491509513618488394423427855051820932431000840557674446469013)
def q11EdgeS002G010082F04LogH2 : Rat := ((34878852921920390459903145349595983908048374734309546996212586344972360695392 : Rat) / 171682987751632008393811597371351954360752141147331786096852574154095796457585)
def q11EdgeS002G010082F04LogH3 : Rat := ((1358501333159039698812143933283373874431481127660479 : Rat) / 9348657526622854020510145404433275866153749447577253)
def q11EdgeS002G010082F04LogH4 : Rat := ((41120280682632748761478004 : Rat) / 363616182088370788101236811)
def q11EdgeS002G010082F04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G010082F04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G010082F04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G010082F04LogP1 : Rat := ((79831408090419145087225 : Rat) / 3672890728165361495972089)
def q11EdgeS002G010082F04LogP2 : Rat := ((6373053717699039333114530923904644852858200625 : Rat) / 13490126301043079394675534494131711206571067023921)
def q11EdgeS002G010082F04LogP3 : Rat := ((508769852119794898959222143262733435390055989201901954041522174515625 : Rat) / 49547759812880810503264530265902439930952998888118841586393239294111340969)
def q11EdgeS002G010082F04LogP4 : Rat := ((40615813688677546529958180971845090196467217853794157216748846371203689209515373312750390625 : Rat) / 181983507618094235551289030315283465481524518772746924225677378683773523551129049063261987986214241)
def q11EdgeS002G010082F04LogP5 : Rat := ((3242417597505249348224310055032636513576079090392761564042077367020086896241527573100835746738436355933168447265625 : Rat) / 668405537809508747848553565671724467631652057696043495058895708262867132253275937699075170335736515675387156921581310319449)
def q11EdgeS002G010082F04LogP6 : Rat := ((258846762425997970042027625542457616620808894108965112368125920923202308182688707553652359817230591581780342996041473039006018203369140625 : Rat) / 2454980502474926649856051402170538289329440586329829254882560885839331009184745371325745522731547978761209471882225746529118659392098068583377858961)
theorem q11EdgeS002G010082F04LogH6_exact : hsum (q11EdgeS002G010082F04LogY ^ 2) 6 0 = q11EdgeS002G010082F04LogH6 := by
  have hBridge1 : q11EdgeS002G010082F04LogY = N3.frac (-282544524085) (1916478731467) := rfl
  have hInt2 : (1916478731467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1916478731467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3672890728165361495972089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-282544524085 : Int) * (-282544524085 : Int) * (3672890728165361495972089 : Int) = (79831408090419145087225 : Int) * 1916478731467 * 1916478731467 := rfl
  have hBridge6 : (q11EdgeS002G010082F04LogY * q11EdgeS002G010082F04LogY) = N3.frac (79831408090419145087225) (3672890728165361495972089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G010082F04LogY ^ 2) = (q11EdgeS002G010082F04LogY * q11EdgeS002G010082F04LogY) := pow_two q11EdgeS002G010082F04LogY
  have hBridge8 : (q11EdgeS002G010082F04LogY ^ 2) = N3.frac (79831408090419145087225) (3672890728165361495972089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G010082F04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G010082F04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G010082F04LogH5_exact : hsum (q11EdgeS002G010082F04LogY ^ 2) 5 1 = q11EdgeS002G010082F04LogH5 := by
  have hBridge1 : q11EdgeS002G010082F04LogY = N3.frac (-282544524085) (1916478731467) := rfl
  have hInt2 : (1916478731467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1916478731467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3672890728165361495972089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-282544524085 : Int) * (-282544524085 : Int) * (3672890728165361495972089 : Int) = (79831408090419145087225 : Int) * 1916478731467 * 1916478731467 := rfl
  have hBridge6 : (q11EdgeS002G010082F04LogY * q11EdgeS002G010082F04LogY) = N3.frac (79831408090419145087225) (3672890728165361495972089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G010082F04LogY ^ 2) = (q11EdgeS002G010082F04LogY * q11EdgeS002G010082F04LogY) := pow_two q11EdgeS002G010082F04LogY
  have hBridge8 : (q11EdgeS002G010082F04LogY ^ 2) = N3.frac (79831408090419145087225) (3672890728165361495972089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G010082F04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G010082F04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3672890728165361495972089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (79831408090419145087225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3672890728165361495972089 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G010082F04LogY ^ 2) * q11EdgeS002G010082F04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G010082F04LogY ^ 2) * q11EdgeS002G010082F04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G010082F04LogY ^ 2) * q11EdgeS002G010082F04LogH6)) = q11EdgeS002G010082F04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G010082F04LogY ^ 2) 5 0 q11EdgeS002G010082F04LogH6 q11EdgeS002G010082F04LogH5 q11EdgeS002G010082F04LogH6_exact hBridge32
theorem q11EdgeS002G010082F04LogH4_exact : hsum (q11EdgeS002G010082F04LogY ^ 2) 4 2 = q11EdgeS002G010082F04LogH4 := by
  have hBridge1 : q11EdgeS002G010082F04LogY = N3.frac (-282544524085) (1916478731467) := rfl
  have hInt2 : (1916478731467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1916478731467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3672890728165361495972089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-282544524085 : Int) * (-282544524085 : Int) * (3672890728165361495972089 : Int) = (79831408090419145087225 : Int) * 1916478731467 * 1916478731467 := rfl
  have hBridge6 : (q11EdgeS002G010082F04LogY * q11EdgeS002G010082F04LogY) = N3.frac (79831408090419145087225) (3672890728165361495972089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G010082F04LogY ^ 2) = (q11EdgeS002G010082F04LogY * q11EdgeS002G010082F04LogY) := pow_two q11EdgeS002G010082F04LogY
  have hBridge8 : (q11EdgeS002G010082F04LogY ^ 2) = N3.frac (79831408090419145087225) (3672890728165361495972089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G010082F04LogH4 = N3.frac (41120280682632748761478004) (363616182088370788101236811) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G010082F04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3672890728165361495972089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (40401798009818976455692979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (79831408090419145087225 : Int) * (1 : Int) * (40401798009818976455692979 : Int) = (79831408090419145087225 : Int) * 3672890728165361495972089 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G010082F04LogY ^ 2) * q11EdgeS002G010082F04LogH5) = N3.frac (79831408090419145087225) (40401798009818976455692979) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (40401798009818976455692979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (363616182088370788101236811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 40401798009818976455692979 + (79831408090419145087225 : Int) * 9) * (363616182088370788101236811 : Int) = (41120280682632748761478004 : Int) * 9 * 40401798009818976455692979 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G010082F04LogY ^ 2) * q11EdgeS002G010082F04LogH5)) = N3.frac (41120280682632748761478004) (363616182088370788101236811) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (363616182088370788101236811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (363616182088370788101236811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (41120280682632748761478004 : Int) * 363616182088370788101236811 = (41120280682632748761478004 : Int) * 363616182088370788101236811 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G010082F04LogY ^ 2) * q11EdgeS002G010082F04LogH5)) = q11EdgeS002G010082F04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G010082F04LogY ^ 2) 4 1 q11EdgeS002G010082F04LogH5 q11EdgeS002G010082F04LogH4 q11EdgeS002G010082F04LogH5_exact hBridge32
theorem q11EdgeS002G010082F04LogH3_exact : hsum (q11EdgeS002G010082F04LogY ^ 2) 3 3 = q11EdgeS002G010082F04LogH3 := by
  have hBridge1 : q11EdgeS002G010082F04LogY = N3.frac (-282544524085) (1916478731467) := rfl
  have hInt2 : (1916478731467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1916478731467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3672890728165361495972089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-282544524085 : Int) * (-282544524085 : Int) * (3672890728165361495972089 : Int) = (79831408090419145087225 : Int) * 1916478731467 * 1916478731467 := rfl
  have hBridge6 : (q11EdgeS002G010082F04LogY * q11EdgeS002G010082F04LogY) = N3.frac (79831408090419145087225) (3672890728165361495972089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G010082F04LogY ^ 2) = (q11EdgeS002G010082F04LogY * q11EdgeS002G010082F04LogY) := pow_two q11EdgeS002G010082F04LogY
  have hBridge8 : (q11EdgeS002G010082F04LogY ^ 2) = N3.frac (79831408090419145087225) (3672890728165361495972089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G010082F04LogH3 = N3.frac (1358501333159039698812143933283373874431481127660479) (9348657526622854020510145404433275866153749447577253) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G010082F04LogH4 = N3.frac (41120280682632748761478004) (363616182088370788101236811) := rfl
  have hInt19 : (3672890728165361495972089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (363616182088370788101236811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1335522503803264860072877914919039409450535635368179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (79831408090419145087225 : Int) * (41120280682632748761478004 : Int) * (1335522503803264860072877914919039409450535635368179 : Int) = (3282689907967834105609431194904923568706498898900 : Int) * 3672890728165361495972089 * 363616182088370788101236811 := rfl
  have hBridge23 : ((q11EdgeS002G010082F04LogY ^ 2) * q11EdgeS002G010082F04LogH4) = N3.frac (3282689907967834105609431194904923568706498898900) (1335522503803264860072877914919039409450535635368179) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1335522503803264860072877914919039409450535635368179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (9348657526622854020510145404433275866153749447577253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1335522503803264860072877914919039409450535635368179 + (3282689907967834105609431194904923568706498898900 : Int) * 7) * (9348657526622854020510145404433275866153749447577253 : Int) = (1358501333159039698812143933283373874431481127660479 : Int) * 7 * 1335522503803264860072877914919039409450535635368179 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G010082F04LogY ^ 2) * q11EdgeS002G010082F04LogH4)) = N3.frac (1358501333159039698812143933283373874431481127660479) (9348657526622854020510145404433275866153749447577253) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (9348657526622854020510145404433275866153749447577253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9348657526622854020510145404433275866153749447577253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1358501333159039698812143933283373874431481127660479 : Int) * 9348657526622854020510145404433275866153749447577253 = (1358501333159039698812143933283373874431481127660479 : Int) * 9348657526622854020510145404433275866153749447577253 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G010082F04LogY ^ 2) * q11EdgeS002G010082F04LogH4)) = q11EdgeS002G010082F04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G010082F04LogY ^ 2) 3 2 q11EdgeS002G010082F04LogH4 q11EdgeS002G010082F04LogH3 q11EdgeS002G010082F04LogH4_exact hBridge32
theorem q11EdgeS002G010082F04LogH2_exact : hsum (q11EdgeS002G010082F04LogY ^ 2) 2 4 = q11EdgeS002G010082F04LogH2 := by
  have hBridge1 : q11EdgeS002G010082F04LogY = N3.frac (-282544524085) (1916478731467) := rfl
  have hInt2 : (1916478731467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1916478731467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3672890728165361495972089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-282544524085 : Int) * (-282544524085 : Int) * (3672890728165361495972089 : Int) = (79831408090419145087225 : Int) * 1916478731467 * 1916478731467 := rfl
  have hBridge6 : (q11EdgeS002G010082F04LogY * q11EdgeS002G010082F04LogY) = N3.frac (79831408090419145087225) (3672890728165361495972089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G010082F04LogY ^ 2) = (q11EdgeS002G010082F04LogY * q11EdgeS002G010082F04LogY) := pow_two q11EdgeS002G010082F04LogY
  have hBridge8 : (q11EdgeS002G010082F04LogY ^ 2) = N3.frac (79831408090419145087225) (3672890728165361495972089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G010082F04LogH2 = N3.frac (34878852921920390459903145349595983908048374734309546996212586344972360695392) (171682987751632008393811597371351954360752141147331786096852574154095796457585) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G010082F04LogH3 = N3.frac (1358501333159039698812143933283373874431481127660479) (9348657526622854020510145404433275866153749447577253) := rfl
  have hInt19 : (3672890728165361495972089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (9348657526622854020510145404433275866153749447577253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (34336597550326401678762319474270390872150428229466357219370514830819159291517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (79831408090419145087225 : Int) * (1358501333159039698812143933283373874431481127660479 : Int) * (34336597550326401678762319474270390872150428229466357219370514830819159291517 : Int) = (108451074318797756228165175065118607179589300968637955368414302830640280775 : Int) * 3672890728165361495972089 * 9348657526622854020510145404433275866153749447577253 := rfl
  have hBridge23 : ((q11EdgeS002G010082F04LogY ^ 2) * q11EdgeS002G010082F04LogH3) = N3.frac (108451074318797756228165175065118607179589300968637955368414302830640280775) (34336597550326401678762319474270390872150428229466357219370514830819159291517) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (34336597550326401678762319474270390872150428229466357219370514830819159291517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (171682987751632008393811597371351954360752141147331786096852574154095796457585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 34336597550326401678762319474270390872150428229466357219370514830819159291517 + (108451074318797756228165175065118607179589300968637955368414302830640280775 : Int) * 5) * (171682987751632008393811597371351954360752141147331786096852574154095796457585 : Int) = (34878852921920390459903145349595983908048374734309546996212586344972360695392 : Int) * 5 * 34336597550326401678762319474270390872150428229466357219370514830819159291517 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G010082F04LogY ^ 2) * q11EdgeS002G010082F04LogH3)) = N3.frac (34878852921920390459903145349595983908048374734309546996212586344972360695392) (171682987751632008393811597371351954360752141147331786096852574154095796457585) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (171682987751632008393811597371351954360752141147331786096852574154095796457585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (171682987751632008393811597371351954360752141147331786096852574154095796457585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (34878852921920390459903145349595983908048374734309546996212586344972360695392 : Int) * 171682987751632008393811597371351954360752141147331786096852574154095796457585 = (34878852921920390459903145349595983908048374734309546996212586344972360695392 : Int) * 171682987751632008393811597371351954360752141147331786096852574154095796457585 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G010082F04LogY ^ 2) * q11EdgeS002G010082F04LogH3)) = q11EdgeS002G010082F04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G010082F04LogY ^ 2) 2 3 q11EdgeS002G010082F04LogH3 q11EdgeS002G010082F04LogH2 q11EdgeS002G010082F04LogH3_exact hBridge32
theorem q11EdgeS002G010082F04LogH1_exact : hsum (q11EdgeS002G010082F04LogY ^ 2) 1 5 = q11EdgeS002G010082F04LogH1 := by
  have hBridge1 : q11EdgeS002G010082F04LogY = N3.frac (-282544524085) (1916478731467) := rfl
  have hInt2 : (1916478731467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1916478731467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3672890728165361495972089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-282544524085 : Int) * (-282544524085 : Int) * (3672890728165361495972089 : Int) = (79831408090419145087225 : Int) * 1916478731467 * 1916478731467 := rfl
  have hBridge6 : (q11EdgeS002G010082F04LogY * q11EdgeS002G010082F04LogY) = N3.frac (79831408090419145087225) (3672890728165361495972089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G010082F04LogY ^ 2) = (q11EdgeS002G010082F04LogY * q11EdgeS002G010082F04LogY) := pow_two q11EdgeS002G010082F04LogY
  have hBridge8 : (q11EdgeS002G010082F04LogY ^ 2) = N3.frac (79831408090419145087225) (3672890728165361495972089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G010082F04LogH1 = N3.frac (42595075848046875391777153412120881500174382056638451376740516941186829501849354577330552073114603111) (126114570779339305237043298008491441578696491509513618488394423427855051820932431000840557674446469013) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G010082F04LogH2 = N3.frac (34878852921920390459903145349595983908048374734309546996212586344972360695392) (171682987751632008393811597371351954360752141147331786096852574154095796457585) := rfl
  have hInt19 : (3672890728165361495972089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (171682987751632008393811597371351954360752141147331786096852574154095796457585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (126114570779339305237043298008491441578696491509513618488394423427855051820932431000840557674446469013 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (79831408090419145087225 : Int) * (34878852921920390459903145349595983908048374734309546996212586344972360695392 : Int) * (126114570779339305237043298008491441578696491509513618488394423427855051820932431000840557674446469013 : Int) = (556885588267106979429387409290400973942218220133911880609042465235145561538544243717032848299113440 : Int) * 3672890728165361495972089 * 171682987751632008393811597371351954360752141147331786096852574154095796457585 := rfl
  have hBridge23 : ((q11EdgeS002G010082F04LogY ^ 2) * q11EdgeS002G010082F04LogH2) = N3.frac (556885588267106979429387409290400973942218220133911880609042465235145561538544243717032848299113440) (126114570779339305237043298008491441578696491509513618488394423427855051820932431000840557674446469013) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (126114570779339305237043298008491441578696491509513618488394423427855051820932431000840557674446469013 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (126114570779339305237043298008491441578696491509513618488394423427855051820932431000840557674446469013 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 126114570779339305237043298008491441578696491509513618488394423427855051820932431000840557674446469013 + (556885588267106979429387409290400973942218220133911880609042465235145561538544243717032848299113440 : Int) * 3) * (126114570779339305237043298008491441578696491509513618488394423427855051820932431000840557674446469013 : Int) = (42595075848046875391777153412120881500174382056638451376740516941186829501849354577330552073114603111 : Int) * 3 * 126114570779339305237043298008491441578696491509513618488394423427855051820932431000840557674446469013 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G010082F04LogY ^ 2) * q11EdgeS002G010082F04LogH2)) = N3.frac (42595075848046875391777153412120881500174382056638451376740516941186829501849354577330552073114603111) (126114570779339305237043298008491441578696491509513618488394423427855051820932431000840557674446469013) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (126114570779339305237043298008491441578696491509513618488394423427855051820932431000840557674446469013 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (126114570779339305237043298008491441578696491509513618488394423427855051820932431000840557674446469013 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (42595075848046875391777153412120881500174382056638451376740516941186829501849354577330552073114603111 : Int) * 126114570779339305237043298008491441578696491509513618488394423427855051820932431000840557674446469013 = (42595075848046875391777153412120881500174382056638451376740516941186829501849354577330552073114603111 : Int) * 126114570779339305237043298008491441578696491509513618488394423427855051820932431000840557674446469013 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G010082F04LogY ^ 2) * q11EdgeS002G010082F04LogH2)) = q11EdgeS002G010082F04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G010082F04LogY ^ 2) 1 4 q11EdgeS002G010082F04LogH2 q11EdgeS002G010082F04LogH1 q11EdgeS002G010082F04LogH2_exact hBridge32
theorem q11EdgeS002G010082F04LogH0_exact : hsum (q11EdgeS002G010082F04LogY ^ 2) 0 6 = q11EdgeS002G010082F04LogH0 := by
  have hBridge1 : q11EdgeS002G010082F04LogY = N3.frac (-282544524085) (1916478731467) := rfl
  have hInt2 : (1916478731467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1916478731467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3672890728165361495972089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-282544524085 : Int) * (-282544524085 : Int) * (3672890728165361495972089 : Int) = (79831408090419145087225 : Int) * 1916478731467 * 1916478731467 := rfl
  have hBridge6 : (q11EdgeS002G010082F04LogY * q11EdgeS002G010082F04LogY) = N3.frac (79831408090419145087225) (3672890728165361495972089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G010082F04LogY ^ 2) = (q11EdgeS002G010082F04LogY * q11EdgeS002G010082F04LogY) := pow_two q11EdgeS002G010082F04LogY
  have hBridge8 : (q11EdgeS002G010082F04LogY ^ 2) = N3.frac (79831408090419145087225) (3672890728165361495972089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G010082F04LogH0 = N3.frac (466605462584657348714679646673318589253200514096733854261476760566728959791725117404271651659062337928592267339544229402735132) (463205037701989562259047621010505056068734875983358142075814725826166922651520224825459093042665405363043299746655848051378157) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G010082F04LogH1 = N3.frac (42595075848046875391777153412120881500174382056638451376740516941186829501849354577330552073114603111) (126114570779339305237043298008491441578696491509513618488394423427855051820932431000840557674446469013) := rfl
  have hInt19 : (3672890728165361495972089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (126114570779339305237043298008491441578696491509513618488394423427855051820932431000840557674446469013 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (463205037701989562259047621010505056068734875983358142075814725826166922651520224825459093042665405363043299746655848051378157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (79831408090419145087225 : Int) * (42595075848046875391777153412120881500174382056638451376740516941186829501849354577330552073114603111 : Int) * (463205037701989562259047621010505056068734875983358142075814725826166922651520224825459093042665405363043299746655848051378157 : Int) = (3400424882667786455632025662813533184465638113375712185662034740562037140204892578812558616396932565548967592888381351356975 : Int) * 3672890728165361495972089 * 126114570779339305237043298008491441578696491509513618488394423427855051820932431000840557674446469013 := rfl
  have hBridge23 : ((q11EdgeS002G010082F04LogY ^ 2) * q11EdgeS002G010082F04LogH1) = N3.frac (3400424882667786455632025662813533184465638113375712185662034740562037140204892578812558616396932565548967592888381351356975) (463205037701989562259047621010505056068734875983358142075814725826166922651520224825459093042665405363043299746655848051378157) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (463205037701989562259047621010505056068734875983358142075814725826166922651520224825459093042665405363043299746655848051378157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (463205037701989562259047621010505056068734875983358142075814725826166922651520224825459093042665405363043299746655848051378157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 463205037701989562259047621010505056068734875983358142075814725826166922651520224825459093042665405363043299746655848051378157 + (3400424882667786455632025662813533184465638113375712185662034740562037140204892578812558616396932565548967592888381351356975 : Int) * 1) * (463205037701989562259047621010505056068734875983358142075814725826166922651520224825459093042665405363043299746655848051378157 : Int) = (466605462584657348714679646673318589253200514096733854261476760566728959791725117404271651659062337928592267339544229402735132 : Int) * 1 * 463205037701989562259047621010505056068734875983358142075814725826166922651520224825459093042665405363043299746655848051378157 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G010082F04LogY ^ 2) * q11EdgeS002G010082F04LogH1)) = N3.frac (466605462584657348714679646673318589253200514096733854261476760566728959791725117404271651659062337928592267339544229402735132) (463205037701989562259047621010505056068734875983358142075814725826166922651520224825459093042665405363043299746655848051378157) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (463205037701989562259047621010505056068734875983358142075814725826166922651520224825459093042665405363043299746655848051378157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (463205037701989562259047621010505056068734875983358142075814725826166922651520224825459093042665405363043299746655848051378157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (466605462584657348714679646673318589253200514096733854261476760566728959791725117404271651659062337928592267339544229402735132 : Int) * 463205037701989562259047621010505056068734875983358142075814725826166922651520224825459093042665405363043299746655848051378157 = (466605462584657348714679646673318589253200514096733854261476760566728959791725117404271651659062337928592267339544229402735132 : Int) * 463205037701989562259047621010505056068734875983358142075814725826166922651520224825459093042665405363043299746655848051378157 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G010082F04LogY ^ 2) * q11EdgeS002G010082F04LogH1)) = q11EdgeS002G010082F04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G010082F04LogY ^ 2) 0 5 q11EdgeS002G010082F04LogH1 q11EdgeS002G010082F04LogH0 q11EdgeS002G010082F04LogH1_exact hBridge32
theorem q11EdgeS002G010082F04LogP0_exact : (q11EdgeS002G010082F04LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G010082F04LogP0 := by
  have hBridge1 : q11EdgeS002G010082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G010082F04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G010082F04LogP1_exact : (q11EdgeS002G010082F04LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G010082F04LogP1 := by
  have hBridge1 : q11EdgeS002G010082F04LogP1 = N3.frac (79831408090419145087225) (3672890728165361495972089) := rfl
  have hBridge2 : q11EdgeS002G010082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G010082F04LogY = N3.frac (-282544524085) (1916478731467) := rfl
  have hInt4 : (1916478731467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1916478731467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3672890728165361495972089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-282544524085 : Int) * (-282544524085 : Int) * (3672890728165361495972089 : Int) = (79831408090419145087225 : Int) * 1916478731467 * 1916478731467 := rfl
  have hBridge8 : (q11EdgeS002G010082F04LogY * q11EdgeS002G010082F04LogY) = N3.frac (79831408090419145087225) (3672890728165361495972089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G010082F04LogY ^ 2) = (q11EdgeS002G010082F04LogY * q11EdgeS002G010082F04LogY) := pow_two q11EdgeS002G010082F04LogY
  have hBridge10 : (q11EdgeS002G010082F04LogY ^ 2) = N3.frac (79831408090419145087225) (3672890728165361495972089) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3672890728165361495972089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3672890728165361495972089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (79831408090419145087225 : Int) * (3672890728165361495972089 : Int) = (79831408090419145087225 : Int) * 1 * 3672890728165361495972089 := rfl
  have hBridge15 : (q11EdgeS002G010082F04LogP0 * (q11EdgeS002G010082F04LogY ^ 2)) = N3.frac (79831408090419145087225) (3672890728165361495972089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3672890728165361495972089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3672890728165361495972089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (79831408090419145087225 : Int) * 3672890728165361495972089 = (79831408090419145087225 : Int) * 3672890728165361495972089 := rfl
  have hBridge19 : (q11EdgeS002G010082F04LogP0 * (q11EdgeS002G010082F04LogY ^ 2)) = q11EdgeS002G010082F04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G010082F04LogY ^ 2) 0 q11EdgeS002G010082F04LogP0 q11EdgeS002G010082F04LogP1 q11EdgeS002G010082F04LogP0_exact hBridge19
theorem q11EdgeS002G010082F04LogP2_exact : (q11EdgeS002G010082F04LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G010082F04LogP2 := by
  have hBridge1 : q11EdgeS002G010082F04LogP2 = N3.frac (6373053717699039333114530923904644852858200625) (13490126301043079394675534494131711206571067023921) := rfl
  have hBridge2 : q11EdgeS002G010082F04LogP1 = N3.frac (79831408090419145087225) (3672890728165361495972089) := rfl
  have hBridge3 : q11EdgeS002G010082F04LogY = N3.frac (-282544524085) (1916478731467) := rfl
  have hInt4 : (1916478731467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1916478731467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3672890728165361495972089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-282544524085 : Int) * (-282544524085 : Int) * (3672890728165361495972089 : Int) = (79831408090419145087225 : Int) * 1916478731467 * 1916478731467 := rfl
  have hBridge8 : (q11EdgeS002G010082F04LogY * q11EdgeS002G010082F04LogY) = N3.frac (79831408090419145087225) (3672890728165361495972089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G010082F04LogY ^ 2) = (q11EdgeS002G010082F04LogY * q11EdgeS002G010082F04LogY) := pow_two q11EdgeS002G010082F04LogY
  have hBridge10 : (q11EdgeS002G010082F04LogY ^ 2) = N3.frac (79831408090419145087225) (3672890728165361495972089) := hBridge9.trans hBridge8
  have hInt11 : (3672890728165361495972089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3672890728165361495972089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (13490126301043079394675534494131711206571067023921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (79831408090419145087225 : Int) * (79831408090419145087225 : Int) * (13490126301043079394675534494131711206571067023921 : Int) = (6373053717699039333114530923904644852858200625 : Int) * 3672890728165361495972089 * 3672890728165361495972089 := rfl
  have hBridge15 : (q11EdgeS002G010082F04LogP1 * (q11EdgeS002G010082F04LogY ^ 2)) = N3.frac (6373053717699039333114530923904644852858200625) (13490126301043079394675534494131711206571067023921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (13490126301043079394675534494131711206571067023921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (13490126301043079394675534494131711206571067023921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6373053717699039333114530923904644852858200625 : Int) * 13490126301043079394675534494131711206571067023921 = (6373053717699039333114530923904644852858200625 : Int) * 13490126301043079394675534494131711206571067023921 := rfl
  have hBridge19 : (q11EdgeS002G010082F04LogP1 * (q11EdgeS002G010082F04LogY ^ 2)) = q11EdgeS002G010082F04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G010082F04LogY ^ 2) 1 q11EdgeS002G010082F04LogP1 q11EdgeS002G010082F04LogP2 q11EdgeS002G010082F04LogP1_exact hBridge19
theorem q11EdgeS002G010082F04LogP3_exact : (q11EdgeS002G010082F04LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G010082F04LogP3 := by
  have hBridge1 : q11EdgeS002G010082F04LogP3 = N3.frac (508769852119794898959222143262733435390055989201901954041522174515625) (49547759812880810503264530265902439930952998888118841586393239294111340969) := rfl
  have hBridge2 : q11EdgeS002G010082F04LogP2 = N3.frac (6373053717699039333114530923904644852858200625) (13490126301043079394675534494131711206571067023921) := rfl
  have hBridge3 : q11EdgeS002G010082F04LogY = N3.frac (-282544524085) (1916478731467) := rfl
  have hInt4 : (1916478731467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1916478731467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3672890728165361495972089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-282544524085 : Int) * (-282544524085 : Int) * (3672890728165361495972089 : Int) = (79831408090419145087225 : Int) * 1916478731467 * 1916478731467 := rfl
  have hBridge8 : (q11EdgeS002G010082F04LogY * q11EdgeS002G010082F04LogY) = N3.frac (79831408090419145087225) (3672890728165361495972089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G010082F04LogY ^ 2) = (q11EdgeS002G010082F04LogY * q11EdgeS002G010082F04LogY) := pow_two q11EdgeS002G010082F04LogY
  have hBridge10 : (q11EdgeS002G010082F04LogY ^ 2) = N3.frac (79831408090419145087225) (3672890728165361495972089) := hBridge9.trans hBridge8
  have hInt11 : (13490126301043079394675534494131711206571067023921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3672890728165361495972089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (49547759812880810503264530265902439930952998888118841586393239294111340969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6373053717699039333114530923904644852858200625 : Int) * (79831408090419145087225 : Int) * (49547759812880810503264530265902439930952998888118841586393239294111340969 : Int) = (508769852119794898959222143262733435390055989201901954041522174515625 : Int) * 13490126301043079394675534494131711206571067023921 * 3672890728165361495972089 := rfl
  have hBridge15 : (q11EdgeS002G010082F04LogP2 * (q11EdgeS002G010082F04LogY ^ 2)) = N3.frac (508769852119794898959222143262733435390055989201901954041522174515625) (49547759812880810503264530265902439930952998888118841586393239294111340969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (49547759812880810503264530265902439930952998888118841586393239294111340969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (49547759812880810503264530265902439930952998888118841586393239294111340969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (508769852119794898959222143262733435390055989201901954041522174515625 : Int) * 49547759812880810503264530265902439930952998888118841586393239294111340969 = (508769852119794898959222143262733435390055989201901954041522174515625 : Int) * 49547759812880810503264530265902439930952998888118841586393239294111340969 := rfl
  have hBridge19 : (q11EdgeS002G010082F04LogP2 * (q11EdgeS002G010082F04LogY ^ 2)) = q11EdgeS002G010082F04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G010082F04LogY ^ 2) 2 q11EdgeS002G010082F04LogP2 q11EdgeS002G010082F04LogP3 q11EdgeS002G010082F04LogP2_exact hBridge19
theorem q11EdgeS002G010082F04LogP4_exact : (q11EdgeS002G010082F04LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G010082F04LogP4 := by
  have hBridge1 : q11EdgeS002G010082F04LogP4 = N3.frac (40615813688677546529958180971845090196467217853794157216748846371203689209515373312750390625) (181983507618094235551289030315283465481524518772746924225677378683773523551129049063261987986214241) := rfl
  have hBridge2 : q11EdgeS002G010082F04LogP3 = N3.frac (508769852119794898959222143262733435390055989201901954041522174515625) (49547759812880810503264530265902439930952998888118841586393239294111340969) := rfl
  have hBridge3 : q11EdgeS002G010082F04LogY = N3.frac (-282544524085) (1916478731467) := rfl
  have hInt4 : (1916478731467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1916478731467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3672890728165361495972089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-282544524085 : Int) * (-282544524085 : Int) * (3672890728165361495972089 : Int) = (79831408090419145087225 : Int) * 1916478731467 * 1916478731467 := rfl
  have hBridge8 : (q11EdgeS002G010082F04LogY * q11EdgeS002G010082F04LogY) = N3.frac (79831408090419145087225) (3672890728165361495972089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G010082F04LogY ^ 2) = (q11EdgeS002G010082F04LogY * q11EdgeS002G010082F04LogY) := pow_two q11EdgeS002G010082F04LogY
  have hBridge10 : (q11EdgeS002G010082F04LogY ^ 2) = N3.frac (79831408090419145087225) (3672890728165361495972089) := hBridge9.trans hBridge8
  have hInt11 : (49547759812880810503264530265902439930952998888118841586393239294111340969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3672890728165361495972089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (181983507618094235551289030315283465481524518772746924225677378683773523551129049063261987986214241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (508769852119794898959222143262733435390055989201901954041522174515625 : Int) * (79831408090419145087225 : Int) * (181983507618094235551289030315283465481524518772746924225677378683773523551129049063261987986214241 : Int) = (40615813688677546529958180971845090196467217853794157216748846371203689209515373312750390625 : Int) * 49547759812880810503264530265902439930952998888118841586393239294111340969 * 3672890728165361495972089 := rfl
  have hBridge15 : (q11EdgeS002G010082F04LogP3 * (q11EdgeS002G010082F04LogY ^ 2)) = N3.frac (40615813688677546529958180971845090196467217853794157216748846371203689209515373312750390625) (181983507618094235551289030315283465481524518772746924225677378683773523551129049063261987986214241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (181983507618094235551289030315283465481524518772746924225677378683773523551129049063261987986214241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (181983507618094235551289030315283465481524518772746924225677378683773523551129049063261987986214241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (40615813688677546529958180971845090196467217853794157216748846371203689209515373312750390625 : Int) * 181983507618094235551289030315283465481524518772746924225677378683773523551129049063261987986214241 = (40615813688677546529958180971845090196467217853794157216748846371203689209515373312750390625 : Int) * 181983507618094235551289030315283465481524518772746924225677378683773523551129049063261987986214241 := rfl
  have hBridge19 : (q11EdgeS002G010082F04LogP3 * (q11EdgeS002G010082F04LogY ^ 2)) = q11EdgeS002G010082F04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G010082F04LogY ^ 2) 3 q11EdgeS002G010082F04LogP3 q11EdgeS002G010082F04LogP4 q11EdgeS002G010082F04LogP3_exact hBridge19
theorem q11EdgeS002G010082F04LogP5_exact : (q11EdgeS002G010082F04LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G010082F04LogP5 := by
  have hBridge1 : q11EdgeS002G010082F04LogP5 = N3.frac (3242417597505249348224310055032636513576079090392761564042077367020086896241527573100835746738436355933168447265625) (668405537809508747848553565671724467631652057696043495058895708262867132253275937699075170335736515675387156921581310319449) := rfl
  have hBridge2 : q11EdgeS002G010082F04LogP4 = N3.frac (40615813688677546529958180971845090196467217853794157216748846371203689209515373312750390625) (181983507618094235551289030315283465481524518772746924225677378683773523551129049063261987986214241) := rfl
  have hBridge3 : q11EdgeS002G010082F04LogY = N3.frac (-282544524085) (1916478731467) := rfl
  have hInt4 : (1916478731467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1916478731467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3672890728165361495972089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-282544524085 : Int) * (-282544524085 : Int) * (3672890728165361495972089 : Int) = (79831408090419145087225 : Int) * 1916478731467 * 1916478731467 := rfl
  have hBridge8 : (q11EdgeS002G010082F04LogY * q11EdgeS002G010082F04LogY) = N3.frac (79831408090419145087225) (3672890728165361495972089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G010082F04LogY ^ 2) = (q11EdgeS002G010082F04LogY * q11EdgeS002G010082F04LogY) := pow_two q11EdgeS002G010082F04LogY
  have hBridge10 : (q11EdgeS002G010082F04LogY ^ 2) = N3.frac (79831408090419145087225) (3672890728165361495972089) := hBridge9.trans hBridge8
  have hInt11 : (181983507618094235551289030315283465481524518772746924225677378683773523551129049063261987986214241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3672890728165361495972089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (668405537809508747848553565671724467631652057696043495058895708262867132253275937699075170335736515675387156921581310319449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (40615813688677546529958180971845090196467217853794157216748846371203689209515373312750390625 : Int) * (79831408090419145087225 : Int) * (668405537809508747848553565671724467631652057696043495058895708262867132253275937699075170335736515675387156921581310319449 : Int) = (3242417597505249348224310055032636513576079090392761564042077367020086896241527573100835746738436355933168447265625 : Int) * 181983507618094235551289030315283465481524518772746924225677378683773523551129049063261987986214241 * 3672890728165361495972089 := rfl
  have hBridge15 : (q11EdgeS002G010082F04LogP4 * (q11EdgeS002G010082F04LogY ^ 2)) = N3.frac (3242417597505249348224310055032636513576079090392761564042077367020086896241527573100835746738436355933168447265625) (668405537809508747848553565671724467631652057696043495058895708262867132253275937699075170335736515675387156921581310319449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (668405537809508747848553565671724467631652057696043495058895708262867132253275937699075170335736515675387156921581310319449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (668405537809508747848553565671724467631652057696043495058895708262867132253275937699075170335736515675387156921581310319449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3242417597505249348224310055032636513576079090392761564042077367020086896241527573100835746738436355933168447265625 : Int) * 668405537809508747848553565671724467631652057696043495058895708262867132253275937699075170335736515675387156921581310319449 = (3242417597505249348224310055032636513576079090392761564042077367020086896241527573100835746738436355933168447265625 : Int) * 668405537809508747848553565671724467631652057696043495058895708262867132253275937699075170335736515675387156921581310319449 := rfl
  have hBridge19 : (q11EdgeS002G010082F04LogP4 * (q11EdgeS002G010082F04LogY ^ 2)) = q11EdgeS002G010082F04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G010082F04LogY ^ 2) 4 q11EdgeS002G010082F04LogP4 q11EdgeS002G010082F04LogP5 q11EdgeS002G010082F04LogP4_exact hBridge19
theorem q11EdgeS002G010082F04LogP6_exact : (q11EdgeS002G010082F04LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G010082F04LogP6 := by
  have hBridge1 : q11EdgeS002G010082F04LogP6 = N3.frac (258846762425997970042027625542457616620808894108965112368125920923202308182688707553652359817230591581780342996041473039006018203369140625) (2454980502474926649856051402170538289329440586329829254882560885839331009184745371325745522731547978761209471882225746529118659392098068583377858961) := rfl
  have hBridge2 : q11EdgeS002G010082F04LogP5 = N3.frac (3242417597505249348224310055032636513576079090392761564042077367020086896241527573100835746738436355933168447265625) (668405537809508747848553565671724467631652057696043495058895708262867132253275937699075170335736515675387156921581310319449) := rfl
  have hBridge3 : q11EdgeS002G010082F04LogY = N3.frac (-282544524085) (1916478731467) := rfl
  have hInt4 : (1916478731467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1916478731467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3672890728165361495972089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-282544524085 : Int) * (-282544524085 : Int) * (3672890728165361495972089 : Int) = (79831408090419145087225 : Int) * 1916478731467 * 1916478731467 := rfl
  have hBridge8 : (q11EdgeS002G010082F04LogY * q11EdgeS002G010082F04LogY) = N3.frac (79831408090419145087225) (3672890728165361495972089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G010082F04LogY ^ 2) = (q11EdgeS002G010082F04LogY * q11EdgeS002G010082F04LogY) := pow_two q11EdgeS002G010082F04LogY
  have hBridge10 : (q11EdgeS002G010082F04LogY ^ 2) = N3.frac (79831408090419145087225) (3672890728165361495972089) := hBridge9.trans hBridge8
  have hInt11 : (668405537809508747848553565671724467631652057696043495058895708262867132253275937699075170335736515675387156921581310319449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3672890728165361495972089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2454980502474926649856051402170538289329440586329829254882560885839331009184745371325745522731547978761209471882225746529118659392098068583377858961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3242417597505249348224310055032636513576079090392761564042077367020086896241527573100835746738436355933168447265625 : Int) * (79831408090419145087225 : Int) * (2454980502474926649856051402170538289329440586329829254882560885839331009184745371325745522731547978761209471882225746529118659392098068583377858961 : Int) = (258846762425997970042027625542457616620808894108965112368125920923202308182688707553652359817230591581780342996041473039006018203369140625 : Int) * 668405537809508747848553565671724467631652057696043495058895708262867132253275937699075170335736515675387156921581310319449 * 3672890728165361495972089 := rfl
  have hBridge15 : (q11EdgeS002G010082F04LogP5 * (q11EdgeS002G010082F04LogY ^ 2)) = N3.frac (258846762425997970042027625542457616620808894108965112368125920923202308182688707553652359817230591581780342996041473039006018203369140625) (2454980502474926649856051402170538289329440586329829254882560885839331009184745371325745522731547978761209471882225746529118659392098068583377858961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2454980502474926649856051402170538289329440586329829254882560885839331009184745371325745522731547978761209471882225746529118659392098068583377858961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2454980502474926649856051402170538289329440586329829254882560885839331009184745371325745522731547978761209471882225746529118659392098068583377858961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (258846762425997970042027625542457616620808894108965112368125920923202308182688707553652359817230591581780342996041473039006018203369140625 : Int) * 2454980502474926649856051402170538289329440586329829254882560885839331009184745371325745522731547978761209471882225746529118659392098068583377858961 = (258846762425997970042027625542457616620808894108965112368125920923202308182688707553652359817230591581780342996041473039006018203369140625 : Int) * 2454980502474926649856051402170538289329440586329829254882560885839331009184745371325745522731547978761209471882225746529118659392098068583377858961 := rfl
  have hBridge19 : (q11EdgeS002G010082F04LogP5 * (q11EdgeS002G010082F04LogY ^ 2)) = q11EdgeS002G010082F04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G010082F04LogY ^ 2) 5 q11EdgeS002G010082F04LogP5 q11EdgeS002G010082F04LogP6 q11EdgeS002G010082F04LogP5_exact hBridge19
def q11EdgeS002G010082F04LogPositive : QI := ⟨((2123080277235 : Rat) / 549755813888), ((2123080277271 : Rat) / 549755813888)⟩
theorem q11EdgeS002G010082F04LogPositive_exact : logPos q11EdgeS002G010082F04LogArgument q11EdgeS002G010082F04LogK = q11EdgeS002G010082F04LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G010082F04LogArgument q11EdgeS002G010082F04LogK q11EdgeS002G010082F04LogDown q11EdgeS002G010082F04LogUp q11EdgeS002G010082F04LogY q11EdgeS002G010082F04LogH0 q11EdgeS002G010082F04LogP6 q11EdgeS002G010082F04LogPositive
    q11EdgeS002G010082F04LogDown_exact q11EdgeS002G010082F04LogUp_exact q11EdgeS002G010082F04LogY_exact q11EdgeS002G010082F04LogH0_exact q11EdgeS002G010082F04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G010082F04LogDown = N3.frac (816967103691) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G010082F04LogUp = N3.frac (204241775923) (274877906944) := rfl
  have hBridge6 : q11EdgeS002G010082F04LogY = N3.frac (-282544524085) (1916478731467) := rfl
  have hBridge7 : q11EdgeS002G010082F04LogH0 = N3.frac (466605462584657348714679646673318589253200514096733854261476760566728959791725117404271651659062337928592267339544229402735132) (463205037701989562259047621010505056068734875983358142075814725826166922651520224825459093042665405363043299746655848051378157) := rfl
  have hBridge8 : q11EdgeS002G010082F04LogP6 = N3.frac (258846762425997970042027625542457616620808894108965112368125920923202308182688707553652359817230591581780342996041473039006018203369140625) (2454980502474926649856051402170538289329440586329829254882560885839331009184745371325745522731547978761209471882225746529118659392098068583377858961) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (816967103691 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 816967103690 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G010082F04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1916478731467 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1916478731466 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-282544524085 : Int) * 1 < (0 : Int) * 1916478731467 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 282544524084 rfl
  have hBridge16 : q11EdgeS002G010082F04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G010082F04LogY) = N3.frac (282544524085) (1916478731467) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-282544524085) (1916478731467))
  have hInt18 : (1916478731467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (463205037701989562259047621010505056068734875983358142075814725826166922651520224825459093042665405363043299746655848051378157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (887722603064232865060294203557756906535598725084127776328203363891850787478180588572590484120307721378690561701064842148922314168472366319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-282544524085 : Int) * (466605462584657348714679646673318589253200514096733854261476760566728959791725117404271651659062337928592267339544229402735132 : Int) * (887722603064232865060294203557756906535598725084127776328203363891850787478180588572590484120307721378690561701064842148922314168472366319 : Int) = (-131836818361443284615387047222548754268129134818539000505216700463613928829540074018130684364066668947381546889462613397403861668249654220 : Int) * 1916478731467 * 463205037701989562259047621010505056068734875983358142075814725826166922651520224825459093042665405363043299746655848051378157 := rfl
  have hBridge22 : (q11EdgeS002G010082F04LogY * q11EdgeS002G010082F04LogH0) = N3.frac (-131836818361443284615387047222548754268129134818539000505216700463613928829540074018130684364066668947381546889462613397403861668249654220) (887722603064232865060294203557756906535598725084127776328203363891850787478180588572590484120307721378690561701064842148922314168472366319) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (887722603064232865060294203557756906535598725084127776328203363891850787478180588572590484120307721378690561701064842148922314168472366319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (887722603064232865060294203557756906535598725084127776328203363891850787478180588572590484120307721378690561701064842148922314168472366319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-131836818361443284615387047222548754268129134818539000505216700463613928829540074018130684364066668947381546889462613397403861668249654220 : Int) * (887722603064232865060294203557756906535598725084127776328203363891850787478180588572590484120307721378690561701064842148922314168472366319 : Int) = (-263673636722886569230774094445097508536258269637078001010433400927227857659080148036261368728133337894763093778925226794807723336499308440 : Int) * 1 * 887722603064232865060294203557756906535598725084127776328203363891850787478180588572590484120307721378690561701064842148922314168472366319 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G010082F04LogY * q11EdgeS002G010082F04LogH0)) = N3.frac (-263673636722886569230774094445097508536258269637078001010433400927227857659080148036261368728133337894763093778925226794807723336499308440) (887722603064232865060294203557756906535598725084127776328203363891850787478180588572590484120307721378690561701064842148922314168472366319) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1916478731467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2454980502474926649856051402170538289329440586329829254882560885839331009184745371325745522731547978761209471882225746529118659392098068583377858961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4704917919159365679889997469385339871134638516946135871660036102553752896058297735085764655442611883117530586779513003532652406529287751842332764863511718625787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (282544524085 : Int) * (258846762425997970042027625542457616620808894108965112368125920923202308182688707553652359817230591581780342996041473039006018203369140625 : Int) * (4704917919159365679889997469385339871134638516946135871660036102553752896058297735085764655442611883117530586779513003532652406529287751842332764863511718625787 : Int) = (73135735300596656476700782907316277249409834893752707805920685650598539999651282111450450608096595081177134368824601038728314054721780581466064453125 : Int) * 1916478731467 * 2454980502474926649856051402170538289329440586329829254882560885839331009184745371325745522731547978761209471882225746529118659392098068583377858961 := rfl
  have hBridge32 : ((-q11EdgeS002G010082F04LogY) * q11EdgeS002G010082F04LogP6) = N3.frac (73135735300596656476700782907316277249409834893752707805920685650598539999651282111450450608096595081177134368824601038728314054721780581466064453125) (4704917919159365679889997469385339871134638516946135871660036102553752896058297735085764655442611883117530586779513003532652406529287751842332764863511718625787) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1916478731467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1916478731467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3672890728165361495972089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-282544524085 : Int) * (-282544524085 : Int) * (3672890728165361495972089 : Int) = (79831408090419145087225 : Int) * 1916478731467 * 1916478731467 := rfl
  have hBridge37 : (q11EdgeS002G010082F04LogY * q11EdgeS002G010082F04LogY) = N3.frac (79831408090419145087225) (3672890728165361495972089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G010082F04LogY ^ 2) = (q11EdgeS002G010082F04LogY * q11EdgeS002G010082F04LogY) := pow_two q11EdgeS002G010082F04LogY
  have hBridge39 : (q11EdgeS002G010082F04LogY ^ 2) = N3.frac (79831408090419145087225) (3672890728165361495972089) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3672890728165361495972089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3672890728165361495972089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3672890728165361495972089 - (79831408090419145087225 : Int) * 1) * (3672890728165361495972089 : Int) = (3593059320074942350884864 : Int) * 1 * 3672890728165361495972089 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G010082F04LogY ^ 2)) = N3.frac (3593059320074942350884864) (3672890728165361495972089) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (4704917919159365679889997469385339871134638516946135871660036102553752896058297735085764655442611883117530586779513003532652406529287751842332764863511718625787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3672890728165361495972089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (4602655083089654362572088074066170707845325749473423124482613259766403342047122432415001180021485605139938847936424772286068673652334797459487233371396596826112 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3593059320074942350884864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (73135735300596656476700782907316277249409834893752707805920685650598539999651282111450450608096595081177134368824601038728314054721780581466064453125 : Int) * 3672890728165361495972089 * (4602655083089654362572088074066170707845325749473423124482613259766403342047122432415001180021485605139938847936424772286068673652334797459487233371396596826112 : Int) = (73135735300596656476700782907316277249409834893752707805920685650598539999651282111450450608096595081177134368824601038728314054721780581466064453125 : Int) * 4704917919159365679889997469385339871134638516946135871660036102553752896058297735085764655442611883117530586779513003532652406529287751842332764863511718625787 * (3593059320074942350884864 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G010082F04LogY) * q11EdgeS002G010082F04LogP6) / ((1 : Rat) - (q11EdgeS002G010082F04LogY ^ 2))) = N3.frac (73135735300596656476700782907316277249409834893752707805920685650598539999651282111450450608096595081177134368824601038728314054721780581466064453125) (4602655083089654362572088074066170707845325749473423124482613259766403342047122432415001180021485605139938847936424772286068673652334797459487233371396596826112) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (4602655083089654362572088074066170707845325749473423124482613259766403342047122432415001180021485605139938847936424772286068673652334797459487233371396596826112 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2301327541544827181286044037033085353922662874736711562241306629883201671023561216207500590010742802569969423968212386143034336826167398729743616685698298413056 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (73135735300596656476700782907316277249409834893752707805920685650598539999651282111450450608096595081177134368824601038728314054721780581466064453125 : Int) * (2301327541544827181286044037033085353922662874736711562241306629883201671023561216207500590010742802569969423968212386143034336826167398729743616685698298413056 : Int) = (73135735300596656476700782907316277249409834893752707805920685650598539999651282111450450608096595081177134368824601038728314054721780581466064453125 : Int) * 1 * 4602655083089654362572088074066170707845325749473423124482613259766403342047122432415001180021485605139938847936424772286068673652334797459487233371396596826112 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G010082F04LogY) * q11EdgeS002G010082F04LogP6) / ((1 : Rat) - (q11EdgeS002G010082F04LogY ^ 2)))) = N3.frac (73135735300596656476700782907316277249409834893752707805920685650598539999651282111450450608096595081177134368824601038728314054721780581466064453125) (2301327541544827181286044037033085353922662874736711562241306629883201671023561216207500590010742802569969423968212386143034336826167398729743616685698298413056) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (6 : Rat) = N3.frac (6) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (6 : Int)
  have hBridge61 : (q11EdgeS002G010082F04LogK : Rat) = (6 : Rat) := by simp only [q11EdgeS002G010082F04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS002G010082F04LogK : Rat) = N3.frac (6) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (6 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G010082F04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((204241775923 : Int) * 1099511627776 - (816967103691 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS002G010082F04LogUp - q11EdgeS002G010082F04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (816967103691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (816967103691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (816967103691 : Int) = (1 : Int) * 1099511627776 * (816967103691 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G010082F04LogUp - q11EdgeS002G010082F04LogDown) / q11EdgeS002G010082F04LogDown) = N3.frac (1) (816967103691) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (887722603064232865060294203557756906535598725084127776328203363891850787478180588572590484120307721378690561701064842148922314168472366319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (2301327541544827181286044037033085353922662874736711562241306629883201671023561216207500590010742802569969423968212386143034336826167398729743616685698298413056 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (531606662096855078877076172554642716756135124064180370877741831503019586006442640943932636292481587393662936936657061199040931806844669106570775454396306933415936 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-263673636722886569230774094445097508536258269637078001010433400927227857659080148036261368728133337894763093778925226794807723336499308440 : Int) * 2301327541544827181286044037033085353922662874736711562241306629883201671023561216207500590010742802569969423968212386143034336826167398729743616685698298413056 - (73135735300596656476700782907316277249409834893752707805920685650598539999651282111450450608096595081177134368824601038728314054721780581466064453125 : Int) * 887722603064232865060294203557756906535598725084127776328203363891850787478180588572590484120307721378690561701064842148922314168472366319) * (531606662096855078877076172554642716756135124064180370877741831503019586006442640943932636292481587393662936936657061199040931806844669106570775454396306933415936 : Int) = (-157899169664431382701076630650662886769529989248362862831202051915507734651232610080782133673812661461161799551723565132893867027624755018548148156034753899247235 : Int) * 887722603064232865060294203557756906535598725084127776328203363891850787478180588572590484120307721378690561701064842148922314168472366319 * 2301327541544827181286044037033085353922662874736711562241306629883201671023561216207500590010742802569969423968212386143034336826167398729743616685698298413056 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G010082F04LogY * q11EdgeS002G010082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G010082F04LogY) * q11EdgeS002G010082F04LogP6) / ((1 : Rat) - (q11EdgeS002G010082F04LogY ^ 2))))) = N3.frac (-157899169664431382701076630650662886769529989248362862831202051915507734651232610080782133673812661461161799551723565132893867027624755018548148156034753899247235) (531606662096855078877076172554642716756135124064180370877741831503019586006442640943932636292481587393662936936657061199040931806844669106570775454396306933415936) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (6 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G010082F04LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (531606662096855078877076172554642716756135124064180370877741831503019586006442640943932636292481587393662936936657061199040931806844669106570775454396306933415936 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (253489810036113299788034521367379530313556253463831124724265018226156037333699532005277937074890893647033184498146563148041215804502806237492931105802682368000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-157899169664431382701076630650662886769529989248362862831202051915507734651232610080782133673812661461161799551723565132893867027624755018548148156034753899247235 : Int) * 500000000000000000000 + (2079441541679835928251 : Int) * 531606662096855078877076172554642716756135124064180370877741831503019586006442640943932636292481587393662936936657061199040931806844669106570775454396306933415936) * (253489810036113299788034521367379530313556253463831124724265018226156037333699532005277937074890893647033184498146563148041215804502806237492931105802682368000000000000000000000 : Int) = (978942291417827829088513070223138443703230791406276298114508705976687042624846430715840885017233324731575510540373819970288445504944155226877964702485981692482185833647256947361 : Int) * 531606662096855078877076172554642716756135124064180370877741831503019586006442640943932636292481587393662936936657061199040931806844669106570775454396306933415936 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G010082F04LogY * q11EdgeS002G010082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G010082F04LogY) * q11EdgeS002G010082F04LogP6) / ((1 : Rat) - (q11EdgeS002G010082F04LogY ^ 2))))) + ((q11EdgeS002G010082F04LogK : Rat) * L2.lo)) = N3.frac (978942291417827829088513070223138443703230791406276298114508705976687042624846430715840885017233324731575510540373819970288445504944155226877964702485981692482185833647256947361) (253489810036113299788034521367379530313556253463831124724265018226156037333699532005277937074890893647033184498146563148041215804502806237492931105802682368000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (887722603064232865060294203557756906535598725084127776328203363891850787478180588572590484120307721378690561701064842148922314168472366319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2301327541544827181286044037033085353922662874736711562241306629883201671023561216207500590010742802569969423968212386143034336826167398729743616685698298413056 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (531606662096855078877076172554642716756135124064180370877741831503019586006442640943932636292481587393662936936657061199040931806844669106570775454396306933415936 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-263673636722886569230774094445097508536258269637078001010433400927227857659080148036261368728133337894763093778925226794807723336499308440 : Int) * 2301327541544827181286044037033085353922662874736711562241306629883201671023561216207500590010742802569969423968212386143034336826167398729743616685698298413056 + (73135735300596656476700782907316277249409834893752707805920685650598539999651282111450450608096595081177134368824601038728314054721780581466064453125 : Int) * 887722603064232865060294203557756906535598725084127776328203363891850787478180588572590484120307721378690561701064842148922314168472366319) * (531606662096855078877076172554642716756135124064180370877741831503019586006442640943932636292481587393662936936657061199040931806844669106570775454396306933415936 : Int) = (-157899169630642672992200975358427125066349869159135519110288300909172377880656084600943241338322553280221172624219729054496901347732273925266685527397432121903485 : Int) * 887722603064232865060294203557756906535598725084127776328203363891850787478180588572590484120307721378690561701064842148922314168472366319 * 2301327541544827181286044037033085353922662874736711562241306629883201671023561216207500590010742802569969423968212386143034336826167398729743616685698298413056 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G010082F04LogY * q11EdgeS002G010082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G010082F04LogY) * q11EdgeS002G010082F04LogP6) / ((1 : Rat) - (q11EdgeS002G010082F04LogY ^ 2))))) = N3.frac (-157899169630642672992200975358427125066349869159135519110288300909172377880656084600943241338322553280221172624219729054496901347732273925266685527397432121903485) (531606662096855078877076172554642716756135124064180370877741831503019586006442640943932636292481587393662936936657061199040931806844669106570775454396306933415936) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (531606662096855078877076172554642716756135124064180370877741831503019586006442640943932636292481587393662936936657061199040931806844669106570775454396306933415936 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (816967103691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (531606662096855078877076172554642716756135124064180370877741831503019586006442640943932636292481587393662936936657061199040931806844669106570775454396306933415936 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-157899169630642672992200975358427125066349869159135519110288300909172377880656084600943241338322553280221172624219729054496901347732273925266685527397432121903485 : Int) * 816967103691 + (1 : Int) * 531606662096855078877076172554642716756135124064180370877741831503019586006442640943932636292481587393662936936657061199040931806844669106570775454396306933415936) * (531606662096855078877076172554642716756135124064180370877741831503019586006442640943932636292481587393662936936657061199040931806844669106570775454396306933415936 : Int) = (-157899169629991965442661840289795684908923704634644677478882967806577845799955892786435613486972996808533061009452325364886670968996483213629654914470313290385789 : Int) * 531606662096855078877076172554642716756135124064180370877741831503019586006442640943932636292481587393662936936657061199040931806844669106570775454396306933415936 * 816967103691 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G010082F04LogY * q11EdgeS002G010082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G010082F04LogY) * q11EdgeS002G010082F04LogP6) / ((1 : Rat) - (q11EdgeS002G010082F04LogY ^ 2))))) + ((q11EdgeS002G010082F04LogUp - q11EdgeS002G010082F04LogDown) / q11EdgeS002G010082F04LogDown)) = N3.frac (-157899169629991965442661840289795684908923704634644677478882967806577845799955892786435613486972996808533061009452325364886670968996483213629654914470313290385789) (531606662096855078877076172554642716756135124064180370877741831503019586006442640943932636292481587393662936936657061199040931806844669106570775454396306933415936) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (6 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G010082F04LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (531606662096855078877076172554642716756135124064180370877741831503019586006442640943932636292481587393662936936657061199040931806844669106570775454396306933415936 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (253489810036113299788034521367379530313556253463831124724265018226156037333699532005277937074890893647033184498146563148041215804502806237492931105802682368000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-157899169629991965442661840289795684908923704634644677478882967806577845799955892786435613486972996808533061009452325364886670968996483213629654914470313290385789 : Int) * 250000000000000000000 + (1039720770839917964127 : Int) * 531606662096855078877076172554642716756135124064180370877741831503019586006442640943932636292481587393662936936657061199040931806844669106570775454396306933415936) * (253489810036113299788034521367379530313556253463831124724265018226156037333699532005277937074890893647033184498146563148041215804502806237492931105802682368000000000000000000000 : Int) = (978942291434249822945708175934812338744633961824560734174868610672824933953917079044319048594731913531191529961010058684682620881954602811083944446636862803389201945367522260319 : Int) * 531606662096855078877076172554642716756135124064180370877741831503019586006442640943932636292481587393662936936657061199040931806844669106570775454396306933415936 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G010082F04LogY * q11EdgeS002G010082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G010082F04LogY) * q11EdgeS002G010082F04LogP6) / ((1 : Rat) - (q11EdgeS002G010082F04LogY ^ 2))))) + ((q11EdgeS002G010082F04LogUp - q11EdgeS002G010082F04LogDown) / q11EdgeS002G010082F04LogDown)) + ((q11EdgeS002G010082F04LogK : Rat) * L2.hi)) = N3.frac (978942291434249822945708175934812338744633961824560734174868610672824933953917079044319048594731913531191529961010058684682620881954602811083944446636862803389201945367522260319) (253489810036113299788034521367379530313556253463831124724265018226156037333699532005277937074890893647033184498146563148041215804502806237492931105802682368000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (253489810036113299788034521367379530313556253463831124724265018226156037333699532005277937074890893647033184498146563148041215804502806237492931105802682368000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (4246160554470 : Int) * 253489810036113299788034521367379530313556253463831124724265018226156037333699532005277937074890893647033184498146563148041215804502806237492931105802682368000000000000000000000 ≤ (978942291417827829088513070223138443703230791406276298114508705976687042624846430715840885017233324731575510540373819970288445504944155226877964702485981692482185833647256947361 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 145411555521331503681016768404430763802538033062031296551174802572769502487340137534175804566760700164844899055467078525255513417850709615605286402251022876023037190217857499136 rfl
  have hInt115 : (978942291417827829088513070223138443703230791406276298114508705976687042624846430715840885017233324731575510540373819970288445504944155226877964702485981692482185833647256947361 : Int) * 1099511627776 < ((4246160554470 : Int)+1) * 253489810036113299788034521367379530313556253463831124724265018226156037333699532005277937074890893647033184498146563148041215804502806237492931105802682368000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 108078254514781796107017752962948766511018220401799828173090215653386534846359394471102132508130193482188285442679484622785702386652096621887644703551659491976962809782142500863 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G010082F04LogY * q11EdgeS002G010082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G010082F04LogY) * q11EdgeS002G010082F04LogP6) / ((1 : Rat) - (q11EdgeS002G010082F04LogY ^ 2))))) + ((q11EdgeS002G010082F04LogK : Rat) * L2.lo))) = N3.frac (4246160554470) 1099511627776 := root129_rdn_cert (4246160554470 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (253489810036113299788034521367379530313556253463831124724265018226156037333699532005277937074890893647033184498146563148041215804502806237492931105802682368000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((4246160554542 : Int)-1) * 253489810036113299788034521367379530313556253463831124724265018226156037333699532005277937074890893647033184498146563148041215804502806237492931105802682368000000000000000000000 < (978942291434249822945708175934812338744633961824560734174868610672824933953917079044319048594731913531191529961010058684682620881954602811083944446636862803389201945367522260319 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 203808240209350789393525013979858933235095123222532841983158064294355464743352537126111169658198648174868074124710425484304903166795083717826483088285047524630223007258503020543 rfl
  have hInt119 : (978942291434249822945708175934812338744633961824560734174868610672824933953917079044319048594731913531191529961010058684682620881954602811083944446636862803389201945367522260319 : Int) * 1099511627776 ≤ (4246160554542 : Int) * 253489810036113299788034521367379530313556253463831124724265018226156037333699532005277937074890893647033184498146563148041215804502806237492931105802682368000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 49681569826762510394509507387520597078461130241298282741106953931800572590346994879166767416692245472165110373436137663736312637707722519666448017517634843369776992741496979456 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G010082F04LogY * q11EdgeS002G010082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G010082F04LogY) * q11EdgeS002G010082F04LogP6) / ((1 : Rat) - (q11EdgeS002G010082F04LogY ^ 2))))) + ((q11EdgeS002G010082F04LogUp - q11EdgeS002G010082F04LogDown) / q11EdgeS002G010082F04LogDown)) + ((q11EdgeS002G010082F04LogK : Rat) * L2.hi))) = N3.frac (4246160554542) 1099511627776 := root129_rup_cert (4246160554542 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G010082F04LogPositive.lo = N3.frac (2123080277235) (549755813888) := rfl
  have hBridge122 : q11EdgeS002G010082F04LogPositive.hi = N3.frac (2123080277271) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (4246160554470 : Int) * 549755813888 = (2123080277235 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G010082F04LogY * q11EdgeS002G010082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G010082F04LogY) * q11EdgeS002G010082F04LogP6) / ((1 : Rat) - (q11EdgeS002G010082F04LogY ^ 2))))) + ((q11EdgeS002G010082F04LogK : Rat) * L2.lo))) = q11EdgeS002G010082F04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (4246160554542 : Int) * 549755813888 = (2123080277271 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G010082F04LogY * q11EdgeS002G010082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G010082F04LogY) * q11EdgeS002G010082F04LogP6) / ((1 : Rat) - (q11EdgeS002G010082F04LogY ^ 2))))) + ((q11EdgeS002G010082F04LogUp - q11EdgeS002G010082F04LogDown) / q11EdgeS002G010082F04LogDown)) + ((q11EdgeS002G010082F04LogK : Rat) * L2.hi))) = q11EdgeS002G010082F04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G010082F04LogValue : QI := ⟨((2123080277235 : Rat) / 549755813888), ((2123080277271 : Rat) / 549755813888)⟩
theorem q11EdgeS002G010082F04LogValue_exact : logI q11EdgeS002G010082F04LogArgument = q11EdgeS002G010082F04LogValue := by
  refine q11LogI082_exact q11EdgeS002G010082F04LogArgument q11EdgeS002G010082F04LogK q11EdgeS002G010082F04LogPositive q11EdgeS002G010082F04LogValue q11EdgeS002G010082F04LogK_exact q11EdgeS002G010082F04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G010082F04LogArgument = N3.frac (3072932465362244445365409278510003218441) (64620200161885910767461520986025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (64620200161885910767461520986025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 64620200161885910767461520986024999999 rfl
  have hInt7 : (0 : Int) * 64620200161885910767461520986025000000 < (3072932465362244445365409278510003218441 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3072932465362244445365409278510003218440 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G010082F04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G010082F04LogPositive.lo = N3.frac (2123080277235) (549755813888) := rfl
  have hBridge10 : q11EdgeS002G010082F04LogPositive.hi = N3.frac (2123080277271) (549755813888) := rfl
  have hBridge11 : q11EdgeS002G010082F04LogValue.lo = N3.frac (2123080277235) (549755813888) := rfl
  have hBridge12 : q11EdgeS002G010082F04LogValue.hi = N3.frac (2123080277271) (549755813888) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2123080277235 : Int) * 549755813888 = (2123080277235 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS002G010082F04LogPositive.lo = q11EdgeS002G010082F04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2123080277271 : Int) * 549755813888 = (2123080277271 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS002G010082F04LogPositive.hi = q11EdgeS002G010082F04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G010082F04AtanMagnitude : Rat := ((55419402651670529021 : Rat) / 1273685634000000000)
def q11EdgeS002G010082F04AtanReduced : Rat := ((1273685634000000000 : Rat) / 55419402651670529021)
def q11EdgeS002G010082F04AtanRatio : Rat := ((1273685634000000000 : Rat) / 55419402651670529021)
def q11EdgeS002G010082F04AtanDown : Rat := ((3158713595 : Rat) / 137438953472)
def q11EdgeS002G010082F04AtanUp : Rat := ((25269708761 : Rat) / 1099511627776)
def q11EdgeS002G010082F04AtanIndex : Nat := 0
theorem q11EdgeS002G010082F04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G010082F04AtanArgument = q11EdgeS002G010082F04AtanMagnitude := by
  have hBridge1 : q11EdgeS002G010082F04AtanArgument = N3.frac (55419402651670529021) (1273685634000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1273685634000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1273685633999999999 rfl
  have hInt5 : (0 : Int) * 1273685634000000000 ≤ (55419402651670529021 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 55419402651670529021 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G010082F04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G010082F04AtanMagnitude = N3.frac (55419402651670529021) (1273685634000000000) := rfl
  have hInt8 : (1273685634000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1273685634000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (55419402651670529021 : Int) * 1273685634000000000 = (55419402651670529021 : Int) * 1273685634000000000 := rfl
  have hBridge11 : q11EdgeS002G010082F04AtanArgument = q11EdgeS002G010082F04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G010082F04AtanReduced_exact : q11AtanPArg082 q11EdgeS002G010082F04AtanMagnitude = q11EdgeS002G010082F04AtanReduced := by
  have hBridge1 : q11EdgeS002G010082F04AtanMagnitude = N3.frac (55419402651670529021) (1273685634000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1273685634000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1273685633999999999 rfl
  have hInt5 : (1 : Int) * 1273685634000000000 < (55419402651670529021 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 54145717017670529020 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G010082F04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1273685634000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (55419402651670529021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (55419402651670529021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1273685634000000000 * (55419402651670529021 : Int) = (1273685634000000000 : Int) * 1 * (55419402651670529021 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G010082F04AtanMagnitude) = N3.frac (1273685634000000000) (55419402651670529021) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G010082F04AtanReduced = N3.frac (1273685634000000000) (55419402651670529021) := rfl
  have hInt14 : (55419402651670529021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (55419402651670529021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1273685634000000000 : Int) * 55419402651670529021 = (1273685634000000000 : Int) * 55419402651670529021 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G010082F04AtanMagnitude) = q11EdgeS002G010082F04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G010082F04AtanIndex_exact : atIdx q11EdgeS002G010082F04AtanReduced = q11EdgeS002G010082F04AtanIndex := by
  have hBridge1 : q11EdgeS002G010082F04AtanReduced = N3.frac (1273685634000000000) (55419402651670529021) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (55419402651670529021 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 55419402651670529020 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (1273685634000000000 : Int) * 8 < (1 : Int) * 55419402651670529021 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 45229917579670529020 rfl
  have hBridge13 : q11EdgeS002G010082F04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G010082F04AtanIndex]
theorem q11EdgeS002G010082F04AtanRatio_exact : (q11EdgeS002G010082F04AtanReduced - (q11EdgeS002G010082F04AtanIndex : Rat) / 4) / (1 + q11EdgeS002G010082F04AtanReduced * ((q11EdgeS002G010082F04AtanIndex : Rat) / 4)) = q11EdgeS002G010082F04AtanRatio := by
  have hBridge1 : q11EdgeS002G010082F04AtanReduced = N3.frac (1273685634000000000) (55419402651670529021) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G010082F04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G010082F04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G010082F04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G010082F04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (55419402651670529021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (55419402651670529021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1273685634000000000 : Int) * 1 - (0 : Int) * 55419402651670529021) * (55419402651670529021 : Int) = (1273685634000000000 : Int) * 55419402651670529021 * 1 := rfl
  have hBridge16 : (q11EdgeS002G010082F04AtanReduced - ((q11EdgeS002G010082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (1273685634000000000) (55419402651670529021) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (55419402651670529021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1273685634000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 55419402651670529021 * 1 := rfl
  have hBridge22 : (q11EdgeS002G010082F04AtanReduced * ((q11EdgeS002G010082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G010082F04AtanReduced * ((q11EdgeS002G010082F04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (55419402651670529021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (55419402651670529021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1273685634000000000 : Int) * 1 * (55419402651670529021 : Int) = (1273685634000000000 : Int) * 55419402651670529021 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G010082F04AtanReduced - ((q11EdgeS002G010082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G010082F04AtanReduced * ((q11EdgeS002G010082F04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (1273685634000000000) (55419402651670529021) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G010082F04AtanRatio = N3.frac (1273685634000000000) (55419402651670529021) := rfl
  have hInt35 : (55419402651670529021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (55419402651670529021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (1273685634000000000 : Int) * 55419402651670529021 = (1273685634000000000 : Int) * 55419402651670529021 := rfl
  have hBridge38 : ((q11EdgeS002G010082F04AtanReduced - ((q11EdgeS002G010082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G010082F04AtanReduced * ((q11EdgeS002G010082F04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G010082F04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G010082F04AtanDown_exact : rdn q11EdgeS002G010082F04AtanRatio = q11EdgeS002G010082F04AtanDown := by
  have hBridge1 : q11EdgeS002G010082F04AtanRatio = N3.frac (1273685634000000000) (55419402651670529021) := rfl
  have hInt2 : 0 < (55419402651670529021 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (25269708760 : Int) * 55419402651670529021 ≤ (1273685634000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 53360574148202076040 rfl
  have hInt4 : (1273685634000000000 : Int) * 1099511627776 < ((25269708760 : Int)+1) * 55419402651670529021 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2058828503468452980 rfl
  have hBridge5 : (rdn q11EdgeS002G010082F04AtanRatio) = N3.frac (25269708760) 1099511627776 := root129_rdn_cert (25269708760 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G010082F04AtanDown = N3.frac (3158713595) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (25269708760 : Int) * 137438953472 = (3158713595 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G010082F04AtanRatio) = q11EdgeS002G010082F04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G010082F04AtanUp_exact : rup q11EdgeS002G010082F04AtanRatio = q11EdgeS002G010082F04AtanUp := by
  have hBridge1 : q11EdgeS002G010082F04AtanRatio = N3.frac (1273685634000000000) (55419402651670529021) := rfl
  have hInt2 : 0 < (55419402651670529021 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((25269708761 : Int)-1) * 55419402651670529021 < (1273685634000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 53360574148202076039 rfl
  have hInt4 : (1273685634000000000 : Int) * 1099511627776 ≤ (25269708761 : Int) * 55419402651670529021 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2058828503468452981 rfl
  have hBridge5 : (rup q11EdgeS002G010082F04AtanRatio) = N3.frac (25269708761) 1099511627776 := root129_rup_cert (25269708761 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G010082F04AtanUp = N3.frac (25269708761) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (25269708761 : Int) * 1099511627776 = (25269708761 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G010082F04AtanRatio) = q11EdgeS002G010082F04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G010082F04AtanH0 : Rat := ((1666307628544960404448890678484146745123106367842791843017820810623728850942130770117318246483578570197544595344057 : Rat) / (693 * 2 ^ 370))
def q11EdgeS002G010082F04AtanH1 : Rat := ((29400389847106590802510840792386540002807389387898337088624962361617191350879446505177320031 : Rat) / (693 * 2 ^ 296))
def q11EdgeS002G010082F04AtanH2 : Rat := ((4669049243735873821835538385894617418536947034878030541172488489506797 : Rat) / (3465 * 2 ^ 222))
def q11EdgeS002G010082F04AtanH3 : Rat := ((35309874544694654428813169652600559792409927119 : Rat) / (693 * 2 ^ 148))
def q11EdgeS002G010082F04AtanH4 : Rat := ((207694328002087248986399 : Rat) / (99 * 2 ^ 74))
def q11EdgeS002G010082F04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G010082F04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G010082F04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G010082F04AtanP1 : Rat := ((9977471575237824025 : Rat) / (1 * 2 ^ 74))
def q11EdgeS002G010082F04AtanP2 : Rat := ((99549939034678745523635739016867200625 : Rat) / (1 * 2 ^ 148))
def q11EdgeS002G010082F04AtanP3 : Rat := ((993256687035165489908465990537292723872600634918120015625 : Rat) / (1 * 2 ^ 222))
def q11EdgeS002G010082F04AtanP4 : Rat := ((9910190361808255004151537145791185393338387624417090378550776206924000390625 : Rat) / (1 * 2 ^ 296))
def q11EdgeS002G010082F04AtanP5 : Rat := ((98878642640137711264634914348001893421538028398718238728045420011386251347154732626375009765625 : Rat) / (1 * 2 ^ 370))
def q11EdgeS002G010082F04AtanP6 : Rat := ((986558846340072685007666337706991865145347232130885188947484809847757141331965226031423766037874175591250244140625 : Rat) / (1 * 2 ^ 444))
theorem q11EdgeS002G010082F04AtanH6_exact : hsum (-q11EdgeS002G010082F04AtanDown ^ 2) 6 0 = q11EdgeS002G010082F04AtanH6 := by
  have hBridge1 : q11EdgeS002G010082F04AtanDown = N3.frac (3158713595) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3158713595 : Int) * (3158713595 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (9977471575237824025 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS002G010082F04AtanDown * q11EdgeS002G010082F04AtanDown) = N3.frac (9977471575237824025) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G010082F04AtanDown ^ 2) = (q11EdgeS002G010082F04AtanDown * q11EdgeS002G010082F04AtanDown) := pow_two q11EdgeS002G010082F04AtanDown
  have hBridge8 : (q11EdgeS002G010082F04AtanDown ^ 2) = N3.frac (9977471575237824025) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G010082F04AtanDown ^ 2)) = N3.frac (-9977471575237824025) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9977471575237824025) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G010082F04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G010082F04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G010082F04AtanH5_exact : hsum (-q11EdgeS002G010082F04AtanDown ^ 2) 5 1 = q11EdgeS002G010082F04AtanH5 := by
  have hBridge1 : q11EdgeS002G010082F04AtanDown = N3.frac (3158713595) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3158713595 : Int) * (3158713595 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (9977471575237824025 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS002G010082F04AtanDown * q11EdgeS002G010082F04AtanDown) = N3.frac (9977471575237824025) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G010082F04AtanDown ^ 2) = (q11EdgeS002G010082F04AtanDown * q11EdgeS002G010082F04AtanDown) := pow_two q11EdgeS002G010082F04AtanDown
  have hBridge8 : (q11EdgeS002G010082F04AtanDown ^ 2) = N3.frac (9977471575237824025) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G010082F04AtanDown ^ 2)) = N3.frac (-9977471575237824025) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9977471575237824025) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G010082F04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G010082F04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-9977471575237824025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G010082F04AtanDown ^ 2)) * q11EdgeS002G010082F04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G010082F04AtanDown ^ 2)) * q11EdgeS002G010082F04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G010082F04AtanDown ^ 2)) * q11EdgeS002G010082F04AtanH6)) = q11EdgeS002G010082F04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G010082F04AtanDown ^ 2) 5 0 q11EdgeS002G010082F04AtanH6 q11EdgeS002G010082F04AtanH5 q11EdgeS002G010082F04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_adcbdf6870641281 : q11EdgeS002G010082F04AtanH4 = N3.frac (207694328002087248986399) (((99 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS002G010082F04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G010082F04AtanH4_exact : hsum (-q11EdgeS002G010082F04AtanDown ^ 2) 4 2 = q11EdgeS002G010082F04AtanH4 := by
  have hBridge1 : q11EdgeS002G010082F04AtanDown = N3.frac (3158713595) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3158713595 : Int) * (3158713595 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (9977471575237824025 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS002G010082F04AtanDown * q11EdgeS002G010082F04AtanDown) = N3.frac (9977471575237824025) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G010082F04AtanDown ^ 2) = (q11EdgeS002G010082F04AtanDown * q11EdgeS002G010082F04AtanDown) := pow_two q11EdgeS002G010082F04AtanDown
  have hBridge8 : (q11EdgeS002G010082F04AtanDown ^ 2) = N3.frac (9977471575237824025) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G010082F04AtanDown ^ 2)) = N3.frac (-9977471575237824025) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9977471575237824025) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G010082F04AtanH4 = N3.frac (207694328002087248986399) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_adcbdf6870641281
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G010082F04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-9977471575237824025 : Int) * (1 : Int) * (((11 * 2 ^ 74 : Nat) : Int) : Int) = (-9977471575237824025 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G010082F04AtanDown ^ 2)) * q11EdgeS002G010082F04AtanH5) = N3.frac (-9977471575237824025) (((11 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 74 : Nat) : Int) + (-9977471575237824025 : Int) * 9) * (((99 * 2 ^ 74 : Nat) : Int) : Int) = (207694328002087248986399 : Int) * 9 * ((11 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G010082F04AtanDown ^ 2)) * q11EdgeS002G010082F04AtanH5)) = N3.frac (207694328002087248986399) (((99 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (207694328002087248986399 : Int) * ((99 * 2 ^ 74 : Nat) : Int) = (207694328002087248986399 : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G010082F04AtanDown ^ 2)) * q11EdgeS002G010082F04AtanH5)) = q11EdgeS002G010082F04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G010082F04AtanDown ^ 2) 4 1 q11EdgeS002G010082F04AtanH5 q11EdgeS002G010082F04AtanH4 q11EdgeS002G010082F04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_6d1b906d68fbede3 : q11EdgeS002G010082F04AtanH3 = N3.frac (35309874544694654428813169652600559792409927119) (((693 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS002G010082F04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G010082F04AtanH3_exact : hsum (-q11EdgeS002G010082F04AtanDown ^ 2) 3 3 = q11EdgeS002G010082F04AtanH3 := by
  have hBridge1 : q11EdgeS002G010082F04AtanDown = N3.frac (3158713595) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3158713595 : Int) * (3158713595 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (9977471575237824025 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS002G010082F04AtanDown * q11EdgeS002G010082F04AtanDown) = N3.frac (9977471575237824025) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G010082F04AtanDown ^ 2) = (q11EdgeS002G010082F04AtanDown * q11EdgeS002G010082F04AtanDown) := pow_two q11EdgeS002G010082F04AtanDown
  have hBridge8 : (q11EdgeS002G010082F04AtanDown ^ 2) = N3.frac (9977471575237824025) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G010082F04AtanDown ^ 2)) = N3.frac (-9977471575237824025) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9977471575237824025) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G010082F04AtanH3 = N3.frac (35309874544694654428813169652600559792409927119) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_6d1b906d68fbede3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G010082F04AtanH4 = N3.frac (207694328002087248986399) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_adcbdf6870641281
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-9977471575237824025 : Int) * (207694328002087248986399 : Int) * (((99 * 2 ^ 148 : Nat) : Int) : Int) = (-2072264253978946768486870182063547580435975 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G010082F04AtanDown ^ 2)) * q11EdgeS002G010082F04AtanH4) = N3.frac (-2072264253978946768486870182063547580435975) (((99 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 148 : Nat) : Int) + (-2072264253978946768486870182063547580435975 : Int) * 7) * (((693 * 2 ^ 148 : Nat) : Int) : Int) = (35309874544694654428813169652600559792409927119 : Int) * 7 * ((99 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G010082F04AtanDown ^ 2)) * q11EdgeS002G010082F04AtanH4)) = N3.frac (35309874544694654428813169652600559792409927119) (((693 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (35309874544694654428813169652600559792409927119 : Int) * ((693 * 2 ^ 148 : Nat) : Int) = (35309874544694654428813169652600559792409927119 : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G010082F04AtanDown ^ 2)) * q11EdgeS002G010082F04AtanH4)) = q11EdgeS002G010082F04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G010082F04AtanDown ^ 2) 3 2 q11EdgeS002G010082F04AtanH4 q11EdgeS002G010082F04AtanH3 q11EdgeS002G010082F04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_26f48ea6514ad7b5 : q11EdgeS002G010082F04AtanH2 = N3.frac (4669049243735873821835538385894617418536947034878030541172488489506797) (((3465 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS002G010082F04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G010082F04AtanH2_exact : hsum (-q11EdgeS002G010082F04AtanDown ^ 2) 2 4 = q11EdgeS002G010082F04AtanH2 := by
  have hBridge1 : q11EdgeS002G010082F04AtanDown = N3.frac (3158713595) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3158713595 : Int) * (3158713595 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (9977471575237824025 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS002G010082F04AtanDown * q11EdgeS002G010082F04AtanDown) = N3.frac (9977471575237824025) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G010082F04AtanDown ^ 2) = (q11EdgeS002G010082F04AtanDown * q11EdgeS002G010082F04AtanDown) := pow_two q11EdgeS002G010082F04AtanDown
  have hBridge8 : (q11EdgeS002G010082F04AtanDown ^ 2) = N3.frac (9977471575237824025) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G010082F04AtanDown ^ 2)) = N3.frac (-9977471575237824025) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9977471575237824025) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G010082F04AtanH2 = N3.frac (4669049243735873821835538385894617418536947034878030541172488489506797) (((3465 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_26f48ea6514ad7b5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G010082F04AtanH3 = N3.frac (35309874544694654428813169652600559792409927119) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_6d1b906d68fbede3
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-9977471575237824025 : Int) * (35309874544694654428813169652600559792409927119 : Int) * (((693 * 2 ^ 222 : Nat) : Int) : Int) = (-352303269594904518104395586306719134137647265424728235742397233975 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G010082F04AtanDown ^ 2)) * q11EdgeS002G010082F04AtanH3) = N3.frac (-352303269594904518104395586306719134137647265424728235742397233975) (((693 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 222 : Nat) : Int) + (-352303269594904518104395586306719134137647265424728235742397233975 : Int) * 5) * (((3465 * 2 ^ 222 : Nat) : Int) : Int) = (4669049243735873821835538385894617418536947034878030541172488489506797 : Int) * 5 * ((693 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G010082F04AtanDown ^ 2)) * q11EdgeS002G010082F04AtanH3)) = N3.frac (4669049243735873821835538385894617418536947034878030541172488489506797) (((3465 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (4669049243735873821835538385894617418536947034878030541172488489506797 : Int) * ((3465 * 2 ^ 222 : Nat) : Int) = (4669049243735873821835538385894617418536947034878030541172488489506797 : Int) * ((3465 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G010082F04AtanDown ^ 2)) * q11EdgeS002G010082F04AtanH3)) = q11EdgeS002G010082F04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G010082F04AtanDown ^ 2) 2 3 q11EdgeS002G010082F04AtanH3 q11EdgeS002G010082F04AtanH2 q11EdgeS002G010082F04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_ba03a73f66bc29a5 : q11EdgeS002G010082F04AtanH1 = N3.frac (29400389847106590802510840792386540002807389387898337088624962361617191350879446505177320031) (((693 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS002G010082F04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G010082F04AtanH1_exact : hsum (-q11EdgeS002G010082F04AtanDown ^ 2) 1 5 = q11EdgeS002G010082F04AtanH1 := by
  have hBridge1 : q11EdgeS002G010082F04AtanDown = N3.frac (3158713595) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3158713595 : Int) * (3158713595 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (9977471575237824025 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS002G010082F04AtanDown * q11EdgeS002G010082F04AtanDown) = N3.frac (9977471575237824025) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G010082F04AtanDown ^ 2) = (q11EdgeS002G010082F04AtanDown * q11EdgeS002G010082F04AtanDown) := pow_two q11EdgeS002G010082F04AtanDown
  have hBridge8 : (q11EdgeS002G010082F04AtanDown ^ 2) = N3.frac (9977471575237824025) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G010082F04AtanDown ^ 2)) = N3.frac (-9977471575237824025) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9977471575237824025) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G010082F04AtanH1 = N3.frac (29400389847106590802510840792386540002807389387898337088624962361617191350879446505177320031) (((693 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_ba03a73f66bc29a5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G010082F04AtanH2 = N3.frac (4669049243735873821835538385894617418536947034878030541172488489506797) (((3465 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_26f48ea6514ad7b5
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-9977471575237824025 : Int) * (4669049243735873821835538385894617418536947034878030541172488489506797 : Int) * (((693 * 2 ^ 296 : Nat) : Int) : Int) = (-9317061222552067989843834023857197373185545653617529934315375936688664453727190345479585 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((3465 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G010082F04AtanDown ^ 2)) * q11EdgeS002G010082F04AtanH2) = N3.frac (-9317061222552067989843834023857197373185545653617529934315375936688664453727190345479585) (((693 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 296 : Nat) : Int) + (-9317061222552067989843834023857197373185545653617529934315375936688664453727190345479585 : Int) * 3) * (((693 * 2 ^ 296 : Nat) : Int) : Int) = (29400389847106590802510840792386540002807389387898337088624962361617191350879446505177320031 : Int) * 3 * ((693 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G010082F04AtanDown ^ 2)) * q11EdgeS002G010082F04AtanH2)) = N3.frac (29400389847106590802510840792386540002807389387898337088624962361617191350879446505177320031) (((693 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (29400389847106590802510840792386540002807389387898337088624962361617191350879446505177320031 : Int) * ((693 * 2 ^ 296 : Nat) : Int) = (29400389847106590802510840792386540002807389387898337088624962361617191350879446505177320031 : Int) * ((693 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G010082F04AtanDown ^ 2)) * q11EdgeS002G010082F04AtanH2)) = q11EdgeS002G010082F04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G010082F04AtanDown ^ 2) 1 4 q11EdgeS002G010082F04AtanH2 q11EdgeS002G010082F04AtanH1 q11EdgeS002G010082F04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_9e40b4a2c339236b : q11EdgeS002G010082F04AtanH0 = N3.frac (1666307628544960404448890678484146745123106367842791843017820810623728850942130770117318246483578570197544595344057) (((693 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS002G010082F04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G010082F04AtanH0_exact : hsum (-q11EdgeS002G010082F04AtanDown ^ 2) 0 6 = q11EdgeS002G010082F04AtanH0 := by
  have hBridge1 : q11EdgeS002G010082F04AtanDown = N3.frac (3158713595) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3158713595 : Int) * (3158713595 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (9977471575237824025 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS002G010082F04AtanDown * q11EdgeS002G010082F04AtanDown) = N3.frac (9977471575237824025) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G010082F04AtanDown ^ 2) = (q11EdgeS002G010082F04AtanDown * q11EdgeS002G010082F04AtanDown) := pow_two q11EdgeS002G010082F04AtanDown
  have hBridge8 : (q11EdgeS002G010082F04AtanDown ^ 2) = N3.frac (9977471575237824025) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G010082F04AtanDown ^ 2)) = N3.frac (-9977471575237824025) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9977471575237824025) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G010082F04AtanH0 = N3.frac (1666307628544960404448890678484146745123106367842791843017820810623728850942130770117318246483578570197544595344057) (((693 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_9e40b4a2c339236b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G010082F04AtanH1 = N3.frac (29400389847106590802510840792386540002807389387898337088624962361617191350879446505177320031) (((693 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_ba03a73f66bc29a5
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-9977471575237824025 : Int) * (29400389847106590802510840792386540002807389387898337088624962361617191350879446505177320031 : Int) * (((693 * 2 ^ 370 : Nat) : Int) : Int) = (-293341554000416724777216376664068287553990704117003471935496086615703967999048834713401138201614072413485544775 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((693 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G010082F04AtanDown ^ 2)) * q11EdgeS002G010082F04AtanH1) = N3.frac (-293341554000416724777216376664068287553990704117003471935496086615703967999048834713401138201614072413485544775) (((693 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 370 : Nat) : Int) + (-293341554000416724777216376664068287553990704117003471935496086615703967999048834713401138201614072413485544775 : Int) * 1) * (((693 * 2 ^ 370 : Nat) : Int) : Int) = (1666307628544960404448890678484146745123106367842791843017820810623728850942130770117318246483578570197544595344057 : Int) * 1 * ((693 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G010082F04AtanDown ^ 2)) * q11EdgeS002G010082F04AtanH1)) = N3.frac (1666307628544960404448890678484146745123106367842791843017820810623728850942130770117318246483578570197544595344057) (((693 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1666307628544960404448890678484146745123106367842791843017820810623728850942130770117318246483578570197544595344057 : Int) * ((693 * 2 ^ 370 : Nat) : Int) = (1666307628544960404448890678484146745123106367842791843017820810623728850942130770117318246483578570197544595344057 : Int) * ((693 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G010082F04AtanDown ^ 2)) * q11EdgeS002G010082F04AtanH1)) = q11EdgeS002G010082F04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G010082F04AtanDown ^ 2) 0 5 q11EdgeS002G010082F04AtanH1 q11EdgeS002G010082F04AtanH0 q11EdgeS002G010082F04AtanH1_exact hBridge33
theorem q11EdgeS002G010082F04AtanP0_exact : (q11EdgeS002G010082F04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G010082F04AtanP0 := by
  have hBridge1 : q11EdgeS002G010082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G010082F04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_2b0b09eadfbf8f6c : q11EdgeS002G010082F04AtanP1 = N3.frac (9977471575237824025) (((1 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS002G010082F04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G010082F04AtanP1_exact : (q11EdgeS002G010082F04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G010082F04AtanP1 := by
  have hBridge1 : q11EdgeS002G010082F04AtanP1 = N3.frac (9977471575237824025) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_2b0b09eadfbf8f6c
  have hBridge2 : q11EdgeS002G010082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G010082F04AtanDown = N3.frac (3158713595) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3158713595 : Int) * (3158713595 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (9977471575237824025 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS002G010082F04AtanDown * q11EdgeS002G010082F04AtanDown) = N3.frac (9977471575237824025) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G010082F04AtanDown ^ 2) = (q11EdgeS002G010082F04AtanDown * q11EdgeS002G010082F04AtanDown) := pow_two q11EdgeS002G010082F04AtanDown
  have hBridge10 : (q11EdgeS002G010082F04AtanDown ^ 2) = N3.frac (9977471575237824025) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (9977471575237824025 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (9977471575237824025 : Int) * 1 * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G010082F04AtanP0 * (q11EdgeS002G010082F04AtanDown ^ 2)) = N3.frac (9977471575237824025) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9977471575237824025 : Int) * ((1 * 2 ^ 74 : Nat) : Int) = (9977471575237824025 : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G010082F04AtanP0 * (q11EdgeS002G010082F04AtanDown ^ 2)) = q11EdgeS002G010082F04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G010082F04AtanDown ^ 2) 0 q11EdgeS002G010082F04AtanP0 q11EdgeS002G010082F04AtanP1 q11EdgeS002G010082F04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_216bcdcf882489ed : q11EdgeS002G010082F04AtanP2 = N3.frac (99549939034678745523635739016867200625) (((1 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS002G010082F04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G010082F04AtanP2_exact : (q11EdgeS002G010082F04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G010082F04AtanP2 := by
  have hBridge1 : q11EdgeS002G010082F04AtanP2 = N3.frac (99549939034678745523635739016867200625) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_216bcdcf882489ed
  have hBridge2 : q11EdgeS002G010082F04AtanP1 = N3.frac (9977471575237824025) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_2b0b09eadfbf8f6c
  have hBridge3 : q11EdgeS002G010082F04AtanDown = N3.frac (3158713595) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3158713595 : Int) * (3158713595 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (9977471575237824025 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS002G010082F04AtanDown * q11EdgeS002G010082F04AtanDown) = N3.frac (9977471575237824025) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G010082F04AtanDown ^ 2) = (q11EdgeS002G010082F04AtanDown * q11EdgeS002G010082F04AtanDown) := pow_two q11EdgeS002G010082F04AtanDown
  have hBridge10 : (q11EdgeS002G010082F04AtanDown ^ 2) = N3.frac (9977471575237824025) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (9977471575237824025 : Int) * (9977471575237824025 : Int) * (((1 * 2 ^ 148 : Nat) : Int) : Int) = (99549939034678745523635739016867200625 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G010082F04AtanP1 * (q11EdgeS002G010082F04AtanDown ^ 2)) = N3.frac (99549939034678745523635739016867200625) (((1 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (99549939034678745523635739016867200625 : Int) * ((1 * 2 ^ 148 : Nat) : Int) = (99549939034678745523635739016867200625 : Int) * ((1 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G010082F04AtanP1 * (q11EdgeS002G010082F04AtanDown ^ 2)) = q11EdgeS002G010082F04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G010082F04AtanDown ^ 2) 1 q11EdgeS002G010082F04AtanP1 q11EdgeS002G010082F04AtanP2 q11EdgeS002G010082F04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_78ced1586133fa16 : q11EdgeS002G010082F04AtanP3 = N3.frac (993256687035165489908465990537292723872600634918120015625) (((1 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS002G010082F04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G010082F04AtanP3_exact : (q11EdgeS002G010082F04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G010082F04AtanP3 := by
  have hBridge1 : q11EdgeS002G010082F04AtanP3 = N3.frac (993256687035165489908465990537292723872600634918120015625) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_78ced1586133fa16
  have hBridge2 : q11EdgeS002G010082F04AtanP2 = N3.frac (99549939034678745523635739016867200625) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_216bcdcf882489ed
  have hBridge3 : q11EdgeS002G010082F04AtanDown = N3.frac (3158713595) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3158713595 : Int) * (3158713595 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (9977471575237824025 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS002G010082F04AtanDown * q11EdgeS002G010082F04AtanDown) = N3.frac (9977471575237824025) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G010082F04AtanDown ^ 2) = (q11EdgeS002G010082F04AtanDown * q11EdgeS002G010082F04AtanDown) := pow_two q11EdgeS002G010082F04AtanDown
  have hBridge10 : (q11EdgeS002G010082F04AtanDown ^ 2) = N3.frac (9977471575237824025) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (99549939034678745523635739016867200625 : Int) * (9977471575237824025 : Int) * (((1 * 2 ^ 222 : Nat) : Int) : Int) = (993256687035165489908465990537292723872600634918120015625 : Int) * ((1 * 2 ^ 148 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G010082F04AtanP2 * (q11EdgeS002G010082F04AtanDown ^ 2)) = N3.frac (993256687035165489908465990537292723872600634918120015625) (((1 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (993256687035165489908465990537292723872600634918120015625 : Int) * ((1 * 2 ^ 222 : Nat) : Int) = (993256687035165489908465990537292723872600634918120015625 : Int) * ((1 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G010082F04AtanP2 * (q11EdgeS002G010082F04AtanDown ^ 2)) = q11EdgeS002G010082F04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G010082F04AtanDown ^ 2) 2 q11EdgeS002G010082F04AtanP2 q11EdgeS002G010082F04AtanP3 q11EdgeS002G010082F04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_48f9f13ba68306c4 : q11EdgeS002G010082F04AtanP4 = N3.frac (9910190361808255004151537145791185393338387624417090378550776206924000390625) (((1 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS002G010082F04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G010082F04AtanP4_exact : (q11EdgeS002G010082F04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G010082F04AtanP4 := by
  have hBridge1 : q11EdgeS002G010082F04AtanP4 = N3.frac (9910190361808255004151537145791185393338387624417090378550776206924000390625) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_48f9f13ba68306c4
  have hBridge2 : q11EdgeS002G010082F04AtanP3 = N3.frac (993256687035165489908465990537292723872600634918120015625) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_78ced1586133fa16
  have hBridge3 : q11EdgeS002G010082F04AtanDown = N3.frac (3158713595) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3158713595 : Int) * (3158713595 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (9977471575237824025 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS002G010082F04AtanDown * q11EdgeS002G010082F04AtanDown) = N3.frac (9977471575237824025) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G010082F04AtanDown ^ 2) = (q11EdgeS002G010082F04AtanDown * q11EdgeS002G010082F04AtanDown) := pow_two q11EdgeS002G010082F04AtanDown
  have hBridge10 : (q11EdgeS002G010082F04AtanDown ^ 2) = N3.frac (9977471575237824025) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (993256687035165489908465990537292723872600634918120015625 : Int) * (9977471575237824025 : Int) * (((1 * 2 ^ 296 : Nat) : Int) : Int) = (9910190361808255004151537145791185393338387624417090378550776206924000390625 : Int) * ((1 * 2 ^ 222 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G010082F04AtanP3 * (q11EdgeS002G010082F04AtanDown ^ 2)) = N3.frac (9910190361808255004151537145791185393338387624417090378550776206924000390625) (((1 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9910190361808255004151537145791185393338387624417090378550776206924000390625 : Int) * ((1 * 2 ^ 296 : Nat) : Int) = (9910190361808255004151537145791185393338387624417090378550776206924000390625 : Int) * ((1 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G010082F04AtanP3 * (q11EdgeS002G010082F04AtanDown ^ 2)) = q11EdgeS002G010082F04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G010082F04AtanDown ^ 2) 3 q11EdgeS002G010082F04AtanP3 q11EdgeS002G010082F04AtanP4 q11EdgeS002G010082F04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_e94e2eeb4b78edda : q11EdgeS002G010082F04AtanP5 = N3.frac (98878642640137711264634914348001893421538028398718238728045420011386251347154732626375009765625) (((1 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS002G010082F04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G010082F04AtanP5_exact : (q11EdgeS002G010082F04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G010082F04AtanP5 := by
  have hBridge1 : q11EdgeS002G010082F04AtanP5 = N3.frac (98878642640137711264634914348001893421538028398718238728045420011386251347154732626375009765625) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_e94e2eeb4b78edda
  have hBridge2 : q11EdgeS002G010082F04AtanP4 = N3.frac (9910190361808255004151537145791185393338387624417090378550776206924000390625) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_48f9f13ba68306c4
  have hBridge3 : q11EdgeS002G010082F04AtanDown = N3.frac (3158713595) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3158713595 : Int) * (3158713595 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (9977471575237824025 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS002G010082F04AtanDown * q11EdgeS002G010082F04AtanDown) = N3.frac (9977471575237824025) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G010082F04AtanDown ^ 2) = (q11EdgeS002G010082F04AtanDown * q11EdgeS002G010082F04AtanDown) := pow_two q11EdgeS002G010082F04AtanDown
  have hBridge10 : (q11EdgeS002G010082F04AtanDown ^ 2) = N3.frac (9977471575237824025) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (9910190361808255004151537145791185393338387624417090378550776206924000390625 : Int) * (9977471575237824025 : Int) * (((1 * 2 ^ 370 : Nat) : Int) : Int) = (98878642640137711264634914348001893421538028398718238728045420011386251347154732626375009765625 : Int) * ((1 * 2 ^ 296 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G010082F04AtanP4 * (q11EdgeS002G010082F04AtanDown ^ 2)) = N3.frac (98878642640137711264634914348001893421538028398718238728045420011386251347154732626375009765625) (((1 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (98878642640137711264634914348001893421538028398718238728045420011386251347154732626375009765625 : Int) * ((1 * 2 ^ 370 : Nat) : Int) = (98878642640137711264634914348001893421538028398718238728045420011386251347154732626375009765625 : Int) * ((1 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G010082F04AtanP4 * (q11EdgeS002G010082F04AtanDown ^ 2)) = q11EdgeS002G010082F04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G010082F04AtanDown ^ 2) 4 q11EdgeS002G010082F04AtanP4 q11EdgeS002G010082F04AtanP5 q11EdgeS002G010082F04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_693d6321c9e062fc : q11EdgeS002G010082F04AtanP6 = N3.frac (986558846340072685007666337706991865145347232130885188947484809847757141331965226031423766037874175591250244140625) (((1 * 2 ^ 444 : Nat) : Int)) := by simp only [q11EdgeS002G010082F04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G010082F04AtanP6_exact : (q11EdgeS002G010082F04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G010082F04AtanP6 := by
  have hBridge1 : q11EdgeS002G010082F04AtanP6 = N3.frac (986558846340072685007666337706991865145347232130885188947484809847757141331965226031423766037874175591250244140625) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_693d6321c9e062fc
  have hBridge2 : q11EdgeS002G010082F04AtanP5 = N3.frac (98878642640137711264634914348001893421538028398718238728045420011386251347154732626375009765625) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_e94e2eeb4b78edda
  have hBridge3 : q11EdgeS002G010082F04AtanDown = N3.frac (3158713595) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3158713595 : Int) * (3158713595 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (9977471575237824025 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS002G010082F04AtanDown * q11EdgeS002G010082F04AtanDown) = N3.frac (9977471575237824025) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G010082F04AtanDown ^ 2) = (q11EdgeS002G010082F04AtanDown * q11EdgeS002G010082F04AtanDown) := pow_two q11EdgeS002G010082F04AtanDown
  have hBridge10 : (q11EdgeS002G010082F04AtanDown ^ 2) = N3.frac (9977471575237824025) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (98878642640137711264634914348001893421538028398718238728045420011386251347154732626375009765625 : Int) * (9977471575237824025 : Int) * (((1 * 2 ^ 444 : Nat) : Int) : Int) = (986558846340072685007666337706991865145347232130885188947484809847757141331965226031423766037874175591250244140625 : Int) * ((1 * 2 ^ 370 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G010082F04AtanP5 * (q11EdgeS002G010082F04AtanDown ^ 2)) = N3.frac (986558846340072685007666337706991865145347232130885188947484809847757141331965226031423766037874175591250244140625) (((1 * 2 ^ 444 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (986558846340072685007666337706991865145347232130885188947484809847757141331965226031423766037874175591250244140625 : Int) * ((1 * 2 ^ 444 : Nat) : Int) = (986558846340072685007666337706991865145347232130885188947484809847757141331965226031423766037874175591250244140625 : Int) * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G010082F04AtanP5 * (q11EdgeS002G010082F04AtanDown ^ 2)) = q11EdgeS002G010082F04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G010082F04AtanDown ^ 2) 5 q11EdgeS002G010082F04AtanP5 q11EdgeS002G010082F04AtanP6 q11EdgeS002G010082F04AtanP5_exact hBridge19
def q11EdgeS002G010082F04AtanSeries : QI := ⟨((1292493785482763640062092491547958176327195278818292025501867303933901415895223147628612774158564412119165047059854112595085499271974136659646889305 : Rat) / (9009 * 2 ^ 481)), ((1292493785533920593716248517879719094266185432478286739838118456823591880546619349991783570036461983525730189983776764876795076541132428921441338023 : Rat) / (9009 * 2 ^ 481))⟩
def q11EdgeS002G010082F04AtanShifted : QI := ⟨((1292493785482763640062092491547958176327195278818292025501867303933901415895223147628612774158564412119165047059854112595085499271974136659646889305 : Rat) / (9009 * 2 ^ 481)), ((1292493785533920593716248517879719094266185432478286739838118456823591880546619349991783570036461983525730189983776764876795076541132428921441338023 : Rat) / (9009 * 2 ^ 481))⟩
def q11EdgeS002G010082F04AtanPositive : QI := ⟨((8302796591140756518090280724716408212655412316933630266706917100937809112747595889131611269664517407828428189923123106621775749559650094291981605734295456256762889 : Rat) / (859165191650390625 * 2 ^ 481)), ((8302796591145635225397657047770695995139863443803982159828745405186845683833744880988741371424253493350431699420661925359139410895965803875115814112796116354194423 : Rat) / (859165191650390625 * 2 ^ 481))⟩
def q11EdgeS002G010082F04AtanValue : QI := ⟨((850921782593 : Rat) / 549755813888), ((425460891297 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_12ffe6f6208e1efc : q11EdgeS002G010082F04AtanSeries.lo = N3.frac (1292493785482763640062092491547958176327195278818292025501867303933901415895223147628612774158564412119165047059854112595085499271974136659646889305) (((9009 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS002G010082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6df3ac66c9ac0d7f : q11EdgeS002G010082F04AtanSeries.hi = N3.frac (1292493785533920593716248517879719094266185432478286739838118456823591880546619349991783570036461983525730189983776764876795076541132428921441338023) (((9009 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS002G010082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G010082F04AtanSeries_exact : atser q11EdgeS002G010082F04AtanRatio = q11EdgeS002G010082F04AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G010082F04AtanRatio q11EdgeS002G010082F04AtanDown q11EdgeS002G010082F04AtanUp q11EdgeS002G010082F04AtanH0 q11EdgeS002G010082F04AtanP6 q11EdgeS002G010082F04AtanSeries
    q11EdgeS002G010082F04AtanDown_exact q11EdgeS002G010082F04AtanUp_exact q11EdgeS002G010082F04AtanH0_exact q11EdgeS002G010082F04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G010082F04AtanDown = N3.frac (3158713595) (137438953472) := rfl
  have hBridge5 : q11EdgeS002G010082F04AtanUp = N3.frac (25269708761) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G010082F04AtanH0 = N3.frac (1666307628544960404448890678484146745123106367842791843017820810623728850942130770117318246483578570197544595344057) (((693 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_9e40b4a2c339236b
  have hBridge7 : q11EdgeS002G010082F04AtanP6 = N3.frac (986558846340072685007666337706991865145347232130885188947484809847757141331965226031423766037874175591250244140625) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_693d6321c9e062fc
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt10 : (0 : Int) * 137438953472 ≤ (3158713595 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3158713595 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G010082F04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (3158713595 : Int) * (1666307628544960404448890678484146745123106367842791843017820810623728850942130770117318246483578570197544595344057 : Int) * (((693 * 2 ^ 407 : Nat) : Int) : Int) = (5263388559737176498269409468796648315795356032736097417295496421791092751064637021837392890109240573933645948932046548354915 : Int) * 137438953472 * ((693 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G010082F04AtanDown * q11EdgeS002G010082F04AtanH0) = N3.frac (5263388559737176498269409468796648315795356032736097417295496421791092751064637021837392890109240573933645948932046548354915) (((693 * 2 ^ 407 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (3158713595 : Int) * (986558846340072685007666337706991865145347232130885188947484809847757141331965226031423766037874175591250244140625 : Int) * (((1 * 2 ^ 481 : Nat) : Int) : Int) = (3116256840201903583421868340138936330989014953127447865712564009922100362583614967532706146989932443339499309214061279296875 : Int) * 137438953472 * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G010082F04AtanDown * q11EdgeS002G010082F04AtanP6) = N3.frac (3116256840201903583421868340138936330989014953127447865712564009922100362583614967532706146989932443339499309214061279296875) (((1 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (3116256840201903583421868340138936330989014953127447865712564009922100362583614967532706146989932443339499309214061279296875 : Int) * 1 * (((13 * 2 ^ 481 : Nat) : Int) : Int) = (3116256840201903583421868340138936330989014953127447865712564009922100362583614967532706146989932443339499309214061279296875 : Int) * ((1 * 2 ^ 481 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G010082F04AtanDown * q11EdgeS002G010082F04AtanP6) / (13 : Rat)) = N3.frac (3116256840201903583421868340138936330989014953127447865712564009922100362583614967532706146989932443339499309214061279296875) (((13 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((693 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt30 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : ((5263388559737176498269409468796648315795356032736097417295496421791092751064637021837392890109240573933645948932046548354915 : Int) * ((13 * 2 ^ 481 : Nat) : Int) - (3116256840201903583421868340138936330989014953127447865712564009922100362583614967532706146989932443339499309214061279296875 : Int) * ((693 * 2 ^ 407 : Nat) : Int)) * (((9009 * 2 ^ 481 : Nat) : Int) : Int) = (1292493785482763640062092491547958176327195278818292025501867303933901415895223147628612774158564412119165047059854112595085499271974136659646889305 : Int) * ((693 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G010082F04AtanDown * q11EdgeS002G010082F04AtanH0) - ((q11EdgeS002G010082F04AtanDown * q11EdgeS002G010082F04AtanP6) / (13 : Rat))) = N3.frac (1292493785482763640062092491547958176327195278818292025501867303933901415895223147628612774158564412119165047059854112595085499271974136659646889305) (((9009 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((693 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt35 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt37 : ((5263388559737176498269409468796648315795356032736097417295496421791092751064637021837392890109240573933645948932046548354915 : Int) * ((13 * 2 ^ 481 : Nat) : Int) + (3116256840201903583421868340138936330989014953127447865712564009922100362583614967532706146989932443339499309214061279296875 : Int) * ((693 * 2 ^ 407 : Nat) : Int)) * (((9009 * 2 ^ 481 : Nat) : Int) : Int) = (1292493785482763640066411623528478014693817988337724591256618078658936058637100761346364805261105302464165377779582158961554045314544825592752358055 : Int) * ((693 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G010082F04AtanDown * q11EdgeS002G010082F04AtanH0) + ((q11EdgeS002G010082F04AtanDown * q11EdgeS002G010082F04AtanP6) / (13 : Rat))) = N3.frac (1292493785482763640066411623528478014693817988337724591256618078658936058637100761346364805261105302464165377779582158961554045314544825592752358055) (((9009 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((25269708761 : Int) * 137438953472 - (3158713595 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge43 : (q11EdgeS002G010082F04AtanUp - q11EdgeS002G010082F04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt47 : ((1292493785482763640066411623528478014693817988337724591256618078658936058637100761346364805261105302464165377779582158961554045314544825592752358055 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 481 : Nat) : Int)) * (((9009 * 2 ^ 481 : Nat) : Int) : Int) = (1292493785533920593716248517879719094266185432478286739838118456823591880546619349991783570036461983525730189983776764876795076541132428921441338023 : Int) * ((9009 * 2 ^ 481 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G010082F04AtanDown * q11EdgeS002G010082F04AtanH0) + ((q11EdgeS002G010082F04AtanDown * q11EdgeS002G010082F04AtanP6) / (13 : Rat))) + (q11EdgeS002G010082F04AtanUp - q11EdgeS002G010082F04AtanDown)) = N3.frac (1292493785533920593716248517879719094266185432478286739838118456823591880546619349991783570036461983525730189983776764876795076541132428921441338023) (((9009 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G010082F04AtanSeries.lo = N3.frac (1292493785482763640062092491547958176327195278818292025501867303933901415895223147628612774158564412119165047059854112595085499271974136659646889305) (((9009 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_12ffe6f6208e1efc
  have hBridge52 : q11EdgeS002G010082F04AtanSeries.hi = N3.frac (1292493785533920593716248517879719094266185432478286739838118456823591880546619349991783570036461983525730189983776764876795076541132428921441338023) (((9009 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_6df3ac66c9ac0d7f
  have hInt53 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt54 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (1292493785482763640062092491547958176327195278818292025501867303933901415895223147628612774158564412119165047059854112595085499271974136659646889305 : Int) * ((9009 * 2 ^ 481 : Nat) : Int) = (1292493785482763640062092491547958176327195278818292025501867303933901415895223147628612774158564412119165047059854112595085499271974136659646889305 : Int) * ((9009 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G010082F04AtanDown * q11EdgeS002G010082F04AtanH0) - ((q11EdgeS002G010082F04AtanDown * q11EdgeS002G010082F04AtanP6) / (13 : Rat))) = q11EdgeS002G010082F04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt58 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (1292493785533920593716248517879719094266185432478286739838118456823591880546619349991783570036461983525730189983776764876795076541132428921441338023 : Int) * ((9009 * 2 ^ 481 : Nat) : Int) = (1292493785533920593716248517879719094266185432478286739838118456823591880546619349991783570036461983525730189983776764876795076541132428921441338023 : Int) * ((9009 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G010082F04AtanDown * q11EdgeS002G010082F04AtanH0) + ((q11EdgeS002G010082F04AtanDown * q11EdgeS002G010082F04AtanP6) / (13 : Rat))) + (q11EdgeS002G010082F04AtanUp - q11EdgeS002G010082F04AtanDown)) = q11EdgeS002G010082F04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_65a9e140200a347e : q11EdgeS002G010082F04AtanShifted.lo = N3.frac (1292493785482763640062092491547958176327195278818292025501867303933901415895223147628612774158564412119165047059854112595085499271974136659646889305) (((9009 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS002G010082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_46df5f0c32356dec : q11EdgeS002G010082F04AtanShifted.hi = N3.frac (1292493785533920593716248517879719094266185432478286739838118456823591880546619349991783570036461983525730189983776764876795076541132428921441338023) (((9009 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS002G010082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G010082F04AtanShifted_exact : atanS q11EdgeS002G010082F04AtanReduced = q11EdgeS002G010082F04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G010082F04AtanReduced q11EdgeS002G010082F04AtanRatio q11EdgeS002G010082F04AtanIndex q11EdgeS002G010082F04AtanSeries q11EdgeS002G010082F04AtanShifted
    q11EdgeS002G010082F04AtanIndex_exact q11EdgeS002G010082F04AtanRatio_exact q11EdgeS002G010082F04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G010082F04AtanSeries.lo = N3.frac (1292493785482763640062092491547958176327195278818292025501867303933901415895223147628612774158564412119165047059854112595085499271974136659646889305) (((9009 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_12ffe6f6208e1efc
  have hBridge5 : q11EdgeS002G010082F04AtanSeries.hi = N3.frac (1292493785533920593716248517879719094266185432478286739838118456823591880546619349991783570036461983525730189983776764876795076541132428921441338023) (((9009 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_6df3ac66c9ac0d7f
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt8 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt9 : ((0 : Int) * ((9009 * 2 ^ 481 : Nat) : Int) + (1292493785482763640062092491547958176327195278818292025501867303933901415895223147628612774158564412119165047059854112595085499271974136659646889305 : Int) * 1) * (((9009 * 2 ^ 481 : Nat) : Int) : Int) = (1292493785482763640062092491547958176327195278818292025501867303933901415895223147628612774158564412119165047059854112595085499271974136659646889305 : Int) * 1 * ((9009 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G010082F04AtanSeries.lo) = N3.frac (1292493785482763640062092491547958176327195278818292025501867303933901415895223147628612774158564412119165047059854112595085499271974136659646889305) (((9009 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt13 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt14 : ((0 : Int) * ((9009 * 2 ^ 481 : Nat) : Int) + (1292493785533920593716248517879719094266185432478286739838118456823591880546619349991783570036461983525730189983776764876795076541132428921441338023 : Int) * 1) * (((9009 * 2 ^ 481 : Nat) : Int) : Int) = (1292493785533920593716248517879719094266185432478286739838118456823591880546619349991783570036461983525730189983776764876795076541132428921441338023 : Int) * 1 * ((9009 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G010082F04AtanSeries.hi) = N3.frac (1292493785533920593716248517879719094266185432478286739838118456823591880546619349991783570036461983525730189983776764876795076541132428921441338023) (((9009 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G010082F04AtanShifted.lo = N3.frac (1292493785482763640062092491547958176327195278818292025501867303933901415895223147628612774158564412119165047059854112595085499271974136659646889305) (((9009 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_65a9e140200a347e
  have hBridge17 : q11EdgeS002G010082F04AtanShifted.hi = N3.frac (1292493785533920593716248517879719094266185432478286739838118456823591880546619349991783570036461983525730189983776764876795076541132428921441338023) (((9009 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_46df5f0c32356dec
  have hInt18 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt19 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt20 : (1292493785482763640062092491547958176327195278818292025501867303933901415895223147628612774158564412119165047059854112595085499271974136659646889305 : Int) * ((9009 * 2 ^ 481 : Nat) : Int) = (1292493785482763640062092491547958176327195278818292025501867303933901415895223147628612774158564412119165047059854112595085499271974136659646889305 : Int) * ((9009 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G010082F04AtanSeries.lo) = q11EdgeS002G010082F04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt23 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt24 : (1292493785533920593716248517879719094266185432478286739838118456823591880546619349991783570036461983525730189983776764876795076541132428921441338023 : Int) * ((9009 * 2 ^ 481 : Nat) : Int) = (1292493785533920593716248517879719094266185432478286739838118456823591880546619349991783570036461983525730189983776764876795076541132428921441338023 : Int) * ((9009 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G010082F04AtanSeries.hi) = q11EdgeS002G010082F04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G010082F04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_d75b4ae5a75b1406 : q11EdgeS002G010082F04AtanPositive.lo = N3.frac (8302796591140756518090280724716408212655412316933630266706917100937809112747595889131611269664517407828428189923123106621775749559650094291981605734295456256762889) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS002G010082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_043862826e2065c3 : q11EdgeS002G010082F04AtanPositive.hi = N3.frac (8302796591145635225397657047770695995139863443803982159828745405186845683833744880988741371424253493350431699420661925359139410895965803875115814112796116354194423) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS002G010082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G010082F04AtanPositive_exact : atanP q11EdgeS002G010082F04AtanMagnitude = q11EdgeS002G010082F04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G010082F04AtanMagnitude q11EdgeS002G010082F04AtanReduced q11EdgeS002G010082F04AtanShifted q11EdgeS002G010082F04AtanPositive
    q11EdgeS002G010082F04AtanReduced_exact q11EdgeS002G010082F04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G010082F04AtanMagnitude = N3.frac (55419402651670529021) (1273685634000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1273685634000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1273685633999999999 rfl
  have hInt7 : (1 : Int) * 1273685634000000000 < (55419402651670529021 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 54145717017670529020 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G010082F04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G010082F04AtanShifted.lo = N3.frac (1292493785482763640062092491547958176327195278818292025501867303933901415895223147628612774158564412119165047059854112595085499271974136659646889305) (((9009 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_65a9e140200a347e
  have hBridge24 : q11EdgeS002G010082F04AtanShifted.hi = N3.frac (1292493785533920593716248517879719094266185432478286739838118456823591880546619349991783570036461983525730189983776764876795076541132428921441338023) (((9009 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_46df5f0c32356dec
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((9009 * 2 ^ 481 : Nat) : Int) - (1292493785533920593716248517879719094266185432478286739838118456823591880546619349991783570036461983525730189983776764876795076541132428921441338023 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) = (8302796591140756518090280724716408212655412316933630266706917100937809112747595889131611269664517407828428189923123106621775749559650094291981605734295456256762889 : Int) * 100000000000000000000 * ((9009 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G010082F04AtanShifted.hi) = N3.frac (8302796591140756518090280724716408212655412316933630266706917100937809112747595889131611269664517407828428189923123106621775749559650094291981605734295456256762889) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt42 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((9009 * 2 ^ 481 : Nat) : Int) - (1292493785482763640062092491547958176327195278818292025501867303933901415895223147628612774158564412119165047059854112595085499271974136659646889305 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) = (8302796591145635225397657047770695995139863443803982159828745405186845683833744880988741371424253493350431699420661925359139410895965803875115814112796116354194423 : Int) * 200000000000000000000 * ((9009 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G010082F04AtanShifted.lo) = N3.frac (8302796591145635225397657047770695995139863443803982159828745405186845683833744880988741371424253493350431699420661925359139410895965803875115814112796116354194423) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G010082F04AtanPositive.lo = N3.frac (8302796591140756518090280724716408212655412316933630266706917100937809112747595889131611269664517407828428189923123106621775749559650094291981605734295456256762889) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_d75b4ae5a75b1406
  have hBridge46 : q11EdgeS002G010082F04AtanPositive.hi = N3.frac (8302796591145635225397657047770695995139863443803982159828745405186845683833744880988741371424253493350431699420661925359139410895965803875115814112796116354194423) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_043862826e2065c3
  have hInt47 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (8302796591140756518090280724716408212655412316933630266706917100937809112747595889131611269664517407828428189923123106621775749559650094291981605734295456256762889 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) = (8302796591140756518090280724716408212655412316933630266706917100937809112747595889131611269664517407828428189923123106621775749559650094291981605734295456256762889 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G010082F04AtanShifted.hi) = q11EdgeS002G010082F04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (8302796591145635225397657047770695995139863443803982159828745405186845683833744880988741371424253493350431699420661925359139410895965803875115814112796116354194423 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) = (8302796591145635225397657047770695995139863443803982159828745405186845683833744880988741371424253493350431699420661925359139410895965803875115814112796116354194423 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G010082F04AtanShifted.lo) = q11EdgeS002G010082F04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G010082F04AtanValue_exact : atanI q11EdgeS002G010082F04AtanArgument = q11EdgeS002G010082F04AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G010082F04AtanArgument q11EdgeS002G010082F04AtanMagnitude q11EdgeS002G010082F04AtanPositive q11EdgeS002G010082F04AtanValue
    q11EdgeS002G010082F04AtanMagnitude_exact q11EdgeS002G010082F04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G010082F04AtanArgument = N3.frac (55419402651670529021) (1273685634000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1273685634000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1273685633999999999 rfl
  have hInt7 : (0 : Int) * 1273685634000000000 ≤ (55419402651670529021 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 55419402651670529021 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G010082F04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G010082F04AtanPositive.lo = N3.frac (8302796591140756518090280724716408212655412316933630266706917100937809112747595889131611269664517407828428189923123106621775749559650094291981605734295456256762889) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_d75b4ae5a75b1406
  have hBridge10 : q11EdgeS002G010082F04AtanPositive.hi = N3.frac (8302796591145635225397657047770695995139863443803982159828745405186845683833744880988741371424253493350431699420661925359139410895965803875115814112796116354194423) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_043862826e2065c3
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1701843565186 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) ≤ (8302796591140756518090280724716408212655412316933630266706917100937809112747595889131611269664517407828428189923123106621775749559650094291981605734295456256762889 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2802186926549749337685717508226925227160543657158955782995818349936720654720638061077897854887712231176927111896088377334894022595219092557888057393967892858404864 rfl
  have hInt13 : (8302796591140756518090280724716408212655412316933630266706917100937809112747595889131611269664517407828428189923123106621775749559650094291981605734295456256762889 : Int) * 1099511627776 < ((1701843565186 : Int)+1) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2562008456483387795438979117140551283552865893940578270442395961522815706025224608230542865193426221005629197321889578610138252203118493334668742606032107141595135 rfl
  have hBridge14 : (rdn q11EdgeS002G010082F04AtanPositive.lo) = N3.frac (1701843565186) 1099511627776 := root129_rdn_cert (1701843565186 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1701843565188 : Int)-1) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) < (8302796591145635225397657047770695995139863443803982159828745405186845683833744880988741371424253493350431699420661925359139410895965803875115814112796116354194423 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2802186956492619137782616618687728631585236626364038811605581593162398658069262809425402583270999171417953258345038728153542974189257356779769563411404597911093247 rfl
  have hInt17 : (8302796591145635225397657047770695995139863443803982159828745405186845683833744880988741371424253493350431699420661925359139410895965803875115814112796116354194423 : Int) * 1099511627776 ≤ (1701843565188 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2562008426540517995342080006679747879128172924735495241832632718297137702676599859883038136810139280764603050872939227791489300609080229112787236588595402088906752 rfl
  have hBridge18 : (rup q11EdgeS002G010082F04AtanPositive.hi) = N3.frac (1701843565188) 1099511627776 := root129_rup_cert (1701843565188 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G010082F04AtanValue.lo = N3.frac (850921782593) (549755813888) := rfl
  have hBridge20 : q11EdgeS002G010082F04AtanValue.hi = N3.frac (425460891297) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1701843565186 : Int) * 549755813888 = (850921782593 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G010082F04AtanPositive.lo) = q11EdgeS002G010082F04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1701843565188 : Int) * 274877906944 = (425460891297 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G010082F04AtanPositive.hi) = q11EdgeS002G010082F04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G010082F04 : EV := ⟨⟨((228944836941 : Rat) / 34359738368), ((3663117391181 : Rat) / 549755813888)⟩, ⟨((2123080277235 : Rat) / 1099511627776), ((2123080277271 : Rat) / 1099511627776)⟩, ⟨((850921782593 : Rat) / 549755813888), ((425460891297 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS002G010082F04AtU_exact : edge q11EdgeS002G010082F04U q11EdgeS002G010082Y = q11EdgeS002G010082F04 := by
  refine q11Edge082_exact q11EdgeS002G010082F04U q11EdgeS002G010082Y q11EdgeS002G010082F04LogArgument q11EdgeS002G010082F04AtanArgument q11EdgeS002G010082F04LogValue q11EdgeS002G010082F04AtanValue q11EdgeS002G010082F04
    q11EdgeS002G010082F04LogArgument_exact q11EdgeS002G010082F04AtanArgument_exact q11EdgeS002G010082F04LogValue_exact q11EdgeS002G010082F04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G010082F04U = N3.frac (55419402651670529021) (8038669054133645000) := rfl
  have hBridge5 : q11EdgeS002G010082Y = N3.frac (254737126800000) (1607733810826729) := rfl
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
  have hInt17 : 0 < (8038669054133645000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8038669054133644999 rfl
  have hInt18 : (0 : Int) * 8038669054133645000 ≤ (55419402651670529021 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 55419402651670529021 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G010082F04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1607733810826729 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1607733810826728 rfl
  have hInt22 : (0 : Int) * 1607733810826729 ≤ (254737126800000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 254737126800000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G010082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G010082F04LogValue.lo = N3.frac (2123080277235) (549755813888) := rfl
  have hBridge25 : q11EdgeS002G010082F04LogValue.hi = N3.frac (2123080277271) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (2123080277235 : Int) * (1099511627776 : Int) = (2123080277235 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G010082F04LogValue.lo) = N3.frac (2123080277235) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (2123080277271 : Int) * (1099511627776 : Int) = (2123080277271 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G010082F04LogValue.hi) = N3.frac (2123080277271) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G010082F04AtanValue.lo = N3.frac (850921782593) (549755813888) := rfl
  have hBridge37 : q11EdgeS002G010082F04AtanValue.hi = N3.frac (425460891297) (274877906944) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((2123080277235 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1023568649459 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G010082F04LogValue.lo) - (1 : Rat)) = N3.frac (1023568649459) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (8038669054133645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (8838610096863042275398123520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (55419402651670529021 : Int) * (1023568649459 : Int) * (8838610096863042275398123520000 : Int) = (56725563125994926800257035449639 : Int) * 8038669054133645000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS002G010082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G010082F04LogValue.lo) - (1 : Rat))) = N3.frac (56725563125994926800257035449639) (8838610096863042275398123520000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1607733810826729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (6905164138174251777654784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (254737126800000 : Int) * (850921782593 : Int) * (6905164138174251777654784 : Int) = (1693448203353711514003125 : Int) * 1607733810826729 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS002G010082Y * q11EdgeS002G010082F04AtanValue.lo) = N3.frac (1693448203353711514003125) (6905164138174251777654784) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (8838610096863042275398123520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (6905164138174251777654784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (8838610096863042275398123520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((56725563125994926800257035449639 : Int) * 6905164138174251777654784 + (1693448203353711514003125 : Int) * 8838610096863042275398123520000) * (8838610096863042275398123520000 : Int) = (58893176826287677538181035449639 : Int) * 8838610096863042275398123520000 * 6905164138174251777654784 := rfl
  have hBridge57 : ((q11EdgeS002G010082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G010082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS002G010082Y * q11EdgeS002G010082F04AtanValue.lo)) = N3.frac (58893176826287677538181035449639) (8838610096863042275398123520000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((2123080277271 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1023568649495 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G010082F04LogValue.hi) - (1 : Rat)) = N3.frac (1023568649495) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (8038669054133645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (1767722019372608455079624704000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (55419402651670529021 : Int) * (1023568649495 : Int) * (1767722019372608455079624704000 : Int) = (11345112625598005059143434898879 : Int) * 8038669054133645000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS002G010082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G010082F04LogValue.hi) - (1 : Rat))) = N3.frac (11345112625598005059143434898879) (1767722019372608455079624704000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1607733810826729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (3452582069087125888827392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (254737126800000 : Int) * (425460891297 : Int) * (3452582069087125888827392 : Int) = (846724101677850823903125 : Int) * 1607733810826729 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS002G010082Y * q11EdgeS002G010082F04AtanValue.hi) = N3.frac (846724101677850823903125) (3452582069087125888827392) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1767722019372608455079624704000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (3452582069087125888827392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1767722019372608455079624704000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((11345112625598005059143434898879 : Int) * 3452582069087125888827392 + (846724101677850823903125 : Int) * 1767722019372608455079624704000) * (1767722019372608455079624704000 : Int) = (11778635365657064680981834898879 : Int) * 1767722019372608455079624704000 * 3452582069087125888827392 := rfl
  have hBridge77 : ((q11EdgeS002G010082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G010082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS002G010082Y * q11EdgeS002G010082F04AtanValue.hi)) = N3.frac (11778635365657064680981834898879) (1767722019372608455079624704000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (8838610096863042275398123520000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (7326234782112 : Int) * 8838610096863042275398123520000 ≤ (58893176826287677538181035449639 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7032178049206512804874487332864 rfl
  have hInt80 : (58893176826287677538181035449639 : Int) * 1099511627776 < ((7326234782112 : Int)+1) * 8838610096863042275398123520000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1806432047656529470523636187135 rfl
  have hBridge81 : (rdn ((q11EdgeS002G010082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G010082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS002G010082Y * q11EdgeS002G010082F04AtanValue.lo))) = N3.frac (7326234782112) 1099511627776 := root129_rdn_cert (7326234782112 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1767722019372608455079624704000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((7326234782362 : Int)-1) * 1767722019372608455079624704000 < (11778635365657064680981834898879 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 530624515312701318734601519103 rfl
  have hInt84 : (11778635365657064680981834898879 : Int) * 1099511627776 ≤ (7326234782362 : Int) * 1767722019372608455079624704000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1237097504059907136345023184896 rfl
  have hBridge85 : (rup ((q11EdgeS002G010082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G010082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS002G010082Y * q11EdgeS002G010082F04AtanValue.hi))) = N3.frac (7326234782362) 1099511627776 := root129_rup_cert (7326234782362 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G010082F04.g.lo = N3.frac (228944836941) (34359738368) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (7326234782112 : Int) * 34359738368 = (228944836941 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G010082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G010082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS002G010082Y * q11EdgeS002G010082F04AtanValue.lo))) = q11EdgeS002G010082F04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G010082F04.g.hi = N3.frac (3663117391181) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7326234782362 : Int) * 549755813888 = (3663117391181 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G010082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G010082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS002G010082Y * q11EdgeS002G010082F04AtanValue.hi))) = q11EdgeS002G010082F04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G010082F04.l.lo = N3.frac (2123080277235) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (2123080277235 : Int) * 1099511627776 = (2123080277235 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G010082F04LogValue.lo) = q11EdgeS002G010082F04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G010082F04.l.hi = N3.frac (2123080277271) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (2123080277271 : Int) * 1099511627776 = (2123080277271 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G010082F04LogValue.hi) = q11EdgeS002G010082F04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G010082F04.a.lo = N3.frac (850921782593) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (850921782593 : Int) * 549755813888 = (850921782593 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS002G010082F04AtanValue.lo = q11EdgeS002G010082F04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G010082F04.a.hi = N3.frac (425460891297) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (425460891297 : Int) * 274877906944 = (425460891297 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS002G010082F04AtanValue.hi = q11EdgeS002G010082F04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G010082F04_exact : edge (q11EdgeS002G010082X + frequencyEdge 4) q11EdgeS002G010082Y = q11EdgeS002G010082F04 := by
  rw [q11EdgeS002G010082F04U_exact]
  exact q11EdgeS002G010082F04AtU_exact

end Li2Lean.P0.Q11Data
end
